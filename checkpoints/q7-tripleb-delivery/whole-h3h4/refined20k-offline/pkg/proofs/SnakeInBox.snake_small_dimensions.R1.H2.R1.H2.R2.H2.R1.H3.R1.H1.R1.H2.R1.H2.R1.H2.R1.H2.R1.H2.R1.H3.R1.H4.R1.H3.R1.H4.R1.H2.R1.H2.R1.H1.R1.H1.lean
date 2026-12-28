import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1298a2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc05792f0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0x1a22c448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf85e925a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf05d9256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121df)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd2d9e33a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21c434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcb58f240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x108159) (leaf 0x101dfc260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c871) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe65c5250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11762744c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11e88c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12e8ac)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1338b6)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c1380)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17e2ec578ab)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13683c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10960b414)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11d80a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10e615266)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x102dfe3fa)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122894)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1318b2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xde1ac3184b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc157b2f4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x10c163) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ce19c31847) (leaf 0x139842))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434859) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1358ba)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc35867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121812)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11862926c)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c336)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16626c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239452865)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x111197) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043e879) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f4768bd)) (.fork (leaf 0x19a2b44888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b826)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x154878))) (.fork (.fork (leaf 0x10915d) (leaf 0x109e0c416)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x102a03) (leaf 0x148689510))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe2dbe37a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f636c5d89b)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0xde1b435863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10aa13) (leaf 0x134838)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff3fc)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc838e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe95cb252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x122814)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x131832)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c71867)) (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x340580a012223846010) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x13a844))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x104151) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10ae0e264)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x10a163) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181df)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b859) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe05b9370)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13583a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238460881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10216d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe65c5388)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437869) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x16625c49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023fc70881)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10c611266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x110197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043f841) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1368bc)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x19a2344580d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x109e0c264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc658523e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10e615428)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1035ff260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1a233c668cb)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a473869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105603262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3182b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x13625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12e82c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc69873)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12689c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0xe21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c678af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec568ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x115623444)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103145) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d21e434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbdd742e6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x85)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xf21d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x121892)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x102dfe260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x20220438841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe75c7250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd259d338)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1941a825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef3dc)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21a432829) (leaf 0x126645274))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e460881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x107147) (leaf 0xd9dac248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1942682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe35bf24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394568a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbfd782ee)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf7de825a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1348b8)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268411c4409922623ec35d8924880f21ac502886e87d7055c1f58236880b16cc11b4403839a12821f5c3eb03ba1c7a200c6430b450fae0ab83ea87ff175c357861f0c2d0ff639d89d70e710fee0e684a687f31c844fd871e84e736741398d9e87ef193c326823287eb1a5c4f6869c87e726f41c343f1912a25221f7c60f13ca18421f6c7410e86255a1f5c1b1046d0fa60f2823687cf251439989fb0e610f4644a8948879f1b5c4718830879b08f44a142398472250a1e5c5b912910f26129864b0b56168a1e3c8e9119d0f164a1824903aa08fa1e1c5c10c1d0f062ea8368877f002448888a311f624921ddc73513ee1ce21dac829105608ca1d2c7450e7e08da1b7c7ab06dd0dc63f287df12ad0cce199833504610dbe3d7823686d3170441585a286cb18644f1861286c303fc080823486bf26a432f434f8992126a1a6c6d510f220ca1a5c49b06930cbc1968230868f1cdc4a24345928e1e2c0d8878e86870c2c1888234868336fc6e74287850e308219fc287183d0cee1438c1c86730a1c60d4337850e3062074c0e9166d0c8e0748b34864303a4599431b81d22cc218cc0e9165d09f613e8b28862b09f4593430f84fa2c92186c27d16450c1613e8b2084ff09fc58542ff84fe2c2217dc27f160d0be613f8b0485e709fc58142eb855a2ab2174c2ad15550b961568aa885970ab455342c5850a2a2a146c28d14f50b061468a78851f0a3c53642af851e29aa140ca5d055e0a0452742bf855e292a15ec8fd0dce21a215dc087076603c215cc7670ede0eac1c242b7865208c215ac5bf0c2d0ace4a2847d05520bf2158c61d0b62181a155c6d310f21bd2149cc33186a0a2e37482ab12890a1e60a8001182d0a0e3a9875712ad009e078802701ed09fe57f8253160109f658e85c3163d09ee586898d161d09de59c8b3b02d305a42ed893e81d32cac12c8b2c81c7038c56b400b80162b9c56b827700160a841568ae701d22a745568abf00162ba45638ad084ef2ac44c28ab281d32b5c54989771529002e15880e9055a2abc1508aa105262a441468a8104fa09ec13f8283050e09dc0058dcd1b962842005c00b143d09de13b8a2c850f0a1c51b42838506291213fc27f14a909ee13d8a6484fb0a2c53940e9855a0a84142828d051e2b0c5628ab115662ab454e8a9f15262a3453d8a6d01d20a0413e8a4d149e292451e8133147503a652e80e914ad0ac65638ad4855f0abc51c824d14750abe13e8a3c855b2a8c12b8aa485430a141498a8e850b0a841568285050209f452f8a6114b229345278a49147a04bc51d42ad851e29ba150c28d14f90a4e149828f051629c2149c28d14fd0a3e533800314d10a3653a824f14ed0a2e13d828514c509ee13f827b14a509fe141827f14850a0e143828314690a1e143828b1b963724507428b80162872143c27714550a1613d828114a109ee13f827b148109fe141827f14650a0e14182851b92371c50642858016286a141c27714510a0613d827d147d09ee13f827b146109fe13f82811b8e371450542818016286213fc277144d09f613d8a2f04fa09fc6e18dc1140d09fe0058a1484fb09dc511427b84f609f46e28dc3141109f60058a1684f7289413bc9391441002e49a8a12801300244e7800a84eb00244e6800a84e700244e5800a84db00244e4800a84bb00244e0800a800f00244d6800a800b00144b3800684b300144b2800684af00144b18006800700144b08006800300044af800284a700044ae8002849f00044ad8002849b00044ac8002846f24ec49b8952846b24e449a8950846724dc49d894e846324d449c894c845f002c4968008844f002c49580088447002c49480088443002c4938008841324840054207923a002a0fcc91b001507b6482800a83d7205c00541e7902a002a0f2c6f3000d0776378800683631bbc00341af8dda001a0d1c6eb000d0686360800a833b173c003419b8b9a001a0c6c5cb000d05f62e2800682b7167c00141598af6001a0abc577000d05562b9800682a715c400341518a9a000a0a7c549000505362a380028297150400341498a7a001a09dc53b000d04de29b8006826b14d400341338a26000a097c511000504ae003850f0009049e003850d00090496003850b0009047e00385090009047600385070009046e00385050009046600185030001045e00185010001045600184ff0001044e00184fd0001044600184fb0001043e00184f90001043600484f70015042e00484f50015042600484ef001503ee00484eb001503b6272800881d7134c00440e5891a0022069c3bf0011031e160800481870aec00240c18572001205ec2b5000902ee159800481330ac40024097850e000204ac2850001024e1408000812309ec000408f84ee0022046c2750011022e139800880ef0564002406b82ae0012034c1550009019e0a8800480cb0534002406382920012030c11b0001017e08b800080bb0264002405b812e001202cc0950009015e048800480ab023c002403b811a0012016c08b000900ae02f800480530174002402780b60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x98c0ba82428867094c21944db849e021403644a9849e130221cc4db129510264a0813f09510f0621c89448013002420442b1856224fa198c94b06620d3a155c00505550da61298368847f094c1e04185928608ec4cb823e830724fc0c189890309128e251894a81eb03d407c43c990560f221fec3fd12890fd61fa89428137095c04d45eb8946252a24dc49b12951296252894a8bd3001c36145e18c1224fa2edc0010d89175613688b08ba720cc4a445d1800a1bd22e7c7311289036606c893c8b9b1a644a145cb8d2a250a2e4c791128d171e3c68946877f1ffc1df428980020a222b2c089127615922e2c78f128d0eee1dd89448b7b1cec4a245b98e6a25122d5c2530241169e127806c81bb037449e40d581aa24f206bc0d71279036e06d893c805f093401742c3800a0b0a0aec25902b906260c4893e8b4b060c49f417f82fe24fa2d1c185127d061e0c3893e8b43094c2d1420f841e2502108c21112810836106894084f3001c13c4213842625022cfc8351291167641b89488b37181c49f45998c0224fa2cbc839129109d613a891e860f0c1c4a242fd85fa25122cac8d11295164e46a894a8b1f0024492458d919a252a2bec69b128515ee41789488af3235c4a5457791a6252a2bac8cf1295127624e894a8a3f08fc4a142418482250a273c24f0a9d12d634e894288571a5c4a144278d26250a17dc00909cd0b96213842b12a90a3e4a48895096a12b201fc03f0a3e24fa052c2fb014a2bd45768aeb020e24f2052c2e5127a2b1c565828f156202945594573838e098c121457192861a544f486988303060449f42d785ae0b7c118456f816e02d4118456b87321f8c1c44569922e0e122b3c26b009603c22afcb6d0c4a2dba1e7c3cf1291145612686fb0a5e14522adc61d056915661b2817d0c4208da2a8c7b50f7a255a29ac53514b5142e2858d928a9b142c6c842e585ca2b8213bc277150d141e2838a968a9705940b582b68a932504043826b0415151e4a386d70fde1e2a2a2c9470732150e36b87928627321c1898c888a83335c3d88cd88a7f18cc0dd8237000a08d229ecbfb04d22fe229dcbcd17522ec229ccc870e8e322229bc7b712ad13f61c2897f071d121e35a869288b3161c349440b890e22a44a243cb874a13f411b431f871626d41c243038f5a1ea44ab42e9927a03744b580d8858b12140b18458855b146439042698d7209a44a142a19286092c11d42858816252a13fc0e303e909f649f80e304a2060213dc7b1128d04e6181894481d3093428a40e382720f2c49f40e18ed21d9411940bf990e0c7c644400b84f614dc074827d051a2c6c13f82e9058a002c14282a1055a2bec5758afd15622b1c0708ab115d62a0c05f893c81c32a2c54f80e315622bac0708a9281c72ab454d8aab15822b440718ae2858b0b1455d8ac7159d0ba656382e915a22b940058afc8a6f05b45a2427b96b22d5c29b8b4704f62d2229bc28d162e0c5419182ff82da2d0a146c2ff0a6e0b94572828d05d22b4a29bcaf905ca2b7c56b8af715da261c57542e5851a2b1c567428f85022ada146c281058a2af2140c2e50a6e14e4146828f0a6a0a0229cc277151114de2838a988a6b295c0298a588a67301c0038c088a2731040028c428a23313c2888c4f05ba3142288c9450dfa3142287cd090772341a286c9491aca225c6b1450b9b1e13a46c645099b5e09d46d842eb9b6e00246dc42e9858a2b04175850705422a72162c2e90a1209dc16245098a0e2a6a13bca83127a01d4542416d967205b459c82771286178459d416d927e05b459d420b84162502283ca9301122a52282cc81192a325c6438c8918f626ec6384503854a0b5c144450192961d9c26d44ff8b7e185227ec6d10e5113ee3f687eb12ad13e63a4823689ef251c2ab87c109ed052e309817d029608da27bc94709e627fc3c844f5929220d44f9883689e71e244a341bd837a25520bec60f02fa184a278c941093e13be03f823489db335c66c87bf128d13ae4a588cd13fe235215bc325056d085610a894089d312d44a444a18942252a05ec351017a0d5a272c603127d138e02682fc82d305a42f08942896b239c25a894a89c307240e5823089b7238c40d88d689b302e41c444d792aa097c10b821089ab24fc0b1893f026206940c344d3843204c40fb44c3828a082a260c1cb00d9029e05380ab046112ee1ee83db046112e622e846712a912de3a8875b046d12ce4a386d70fc61d9c47184b18f16251a256c831129112a610c8212893f082c1088065091f086c11a448d9a9621f46a6448b86de0d4c244c7bb0f8208da237c62d12ad07d60f8897103e911b622a89b9089d014e029853312890fee26483fa88d71bfc11944659b2a13446cb446390fe220c4ab4031806224f2180c301128911865b98b8888bf2ef410f8bbe88b717541e144419286175c34e443b8f26251a0adc14f02b608ca21cc6e7114e0f9a21bc3d308fe113211dc23b128510d62ee84338b5a168a218cd7704da35e2217c9a5047510966a58d4d1112222c11b44238da21e4a07ac97301e9108646889ed11ad107e6558cbe84bb344c12e8d1488233664208441d8dae252220cc3270709105e1e9849a84e709cc6d1441184e63682207c87710ea255a1e4c5d50b820f22206c8fb11ea255a205c4a51346126a11ec943047a)) (q (ReplayFast.packedGroup 6 0x155427347958aae1e523d1c4ad0336165a28bc51701d11e7e36b81498e420524394479b928e1b5c47984b08f2f05c4242844c8f27252436b85b7051d1e462a4878d0f1f170c434478d9282133c0a385488e9b251c2ab87328e5f2524379872e8a8f251c47985468cdf1a942204669815202b411846658816114227cc4f90cd219b43a644f98cca19b4337866909f2255a3a6c74d046d1e2e107899104211e260f181e10d711e0e0ba8177056d1dfe4a584c905091df6471894b09d2073425045cd884e279c2e6477983b2075c35c405f89521384118805f03dd1dbe4a08219027e08523b1c5e50bc608ca3adc5e7089d1d660b282308eaf0eac05183908eab228431186128ea7098412147518bbe1774119474f86ca188c30f840c8e97146407444a9865202a425447498252057c2d5473b9282086c03f820e8e73251c2aa88f30e651cde4a488f30dae174a39ac5dd08651cce4a386d70d251cc611b83a50dbe16f2397c9490b2e167436985b5046d1c5e3f087e7081d1c4640e881f04651c2e36685da8ddb20743764709899213442c64707849202bc0e382428deb08c427081208de721e443d82368abb15742a746f18d9a17f210ac941042625e410a46ef859e02b401a46ed8d9e17f2375c44f1332115a374c033015a058401746e1854e0a2236dc94b0992126c364c1e303c208c2363c6b10d421732362c1a5035208d2361c0b907560e42254c08500e212a2360c93f04a204a40c046bf9036252201ac03502e600ba35ec57f09cd1aee3f789468d730b8417182308d5b208c41282328d57208c37085da8d3f33946658cad196d1a4e4a387e3096118f64a185e50b16109a31ccd2f1a810ce66918cff067118de66d8cec85830b0466646259966333230cccb3198d18366468ca28c17318463b453398c231f2288c5330a2118265e18bd88c0f2f0c5ef45098a122eb2302cb97175915b65cb8bb286330c645c4416d82da2d9229fcb4d16c914f60b68b5e8a272d345af4337861a18f466e430d858218e466442c1858218dc65a42c18582189465242c1858214f464742c18526144c63c429385260b04186833718550a4e1498c62858314fc160861917e114fe286860d17b51436285860b1789142e2848609175d142628486071731142618c86051715135e4d184af128212ac26b4319860a0c645ba430582da0c145b0416d85e605b45a744df8772203a26ec62b036614fa239c9430bca1ad42c186928803178c40f82530b8216bc200443584a620943268434877b24042b6439d877a0e7214cc3bd0531070626f81c0855f1374239429589ba0a52140c28115b60abc2868af285e70a04179850915b910c6218850a8c9310c432445358a6a192234ecd471aad1a6e6a48d548d33351c6aa46979a5234ea34acd291a711a4667b833e8d173354674468999a633a233dccd519cd19de6698ce68ceb32ac660467199063262335cc851931199e6428c9a8cc70c84636428797ca0a1a32ecbe7050d196e5dc8bce8caf2eec5e8465597222e8a005c00b1701194e0058b7e8503194c1408ab88ca72ad456642eb9b4e0baa191cda505d50c566d38daa85ff36946d540a5814a2da215fc0a516cd002e052800b16d50a3615f8b50814b194c17f8323062a02941468b188ca70afc5aa464b857e2d4a175cda905d509ce6cd82728a17362c28546499b12142a2a6cd870a9918fe6c2854c8863358421845359abe10c2287cd5d0a69141e6ad8506867f341419f433b9a060cea12ecd0104ba143c686425d84ba346231eccc50c7332c431bcca10c4b322c29ecc750a270a4c62f432198620c8218dcc2f06350c3e616830e8a2330a41864293866e14442898c27052630da289c513188914462888c52850f2fdc14342f997ea0be2165cbf3059514ce5f782c0866f186419b853317da14f45fe45338a66302a30ccbd70c1b2f04305cbab0c132e54303cb870c0b2dc418ccb5d060b05b45a542f395e20aba0b6c50d02da0c641828b1115de0bca0b6c16d1679143656c8509956a2b2213bca4904ed0d06523827685d70d0417585091b690bae1758dbc86830d0428685091b6514361758dba886310c46ba850d1ad510c62188d7e8a6b14d46b9850d1ad114d62188d7c8a0f141c6b8850d1acd141e2188d7a867f0cfc2878d10867f097468e433b8676143c687433b84ba346a19cc3390a1e342a19cc25d1a2d0c861908339052630fa19cc51318990c862888c5a86370c6c190829318790c862898c4a8637144462c430f861e0c6c1498c3a8637144c624430f8a22315a186c30d061e0a4c61c430f8a26311a186c51118a90a1e143830d0a7a3012186c53318250be619f82f90a7a300a17cc53318210b2e19d82cb0a7a3002165c533181d0b0619c82c10a7a2ffa160c53318190afe15f8321014a2c5418742bf82da2d02157c2af06360c3417c8b12855f05b459f42778596141c13b82c1055e0afc29a4603807e24f2300c821129117fe6b6840b1add127e24f89408697252c264834a8983093c04084c08243094c0b78143024114de66b8cd909da14da2fec0010e061b8c36242a19286059c1504553928e238c2a2454f849e154c2a744ff8c3a13fa18fc32b07560c7a036c24f00e201b222cc9430d6a1162281c0010a0517ee127809d010201b22f7c943122e11620edc0b903b6) (q (ReplayFast.packedGroup 6 0x252c3b088fd0b61261e679833a930b14c4307497b92f625224c0c04f005d25fe3b0894a92f71bcc2da85d292db0eb41c840b1816224f207cc0f712da03e24bbc6910d29241604f816110ad2106182890708c206b45ad402d805a00ec0f942e9927a01cc174478b99be09764828cef04b9016e3c5894080b3016402e81f280af015c02d81f280f71884420401f8042007c00c848f00f523be477827492eb14e44a24747990e26ec644431d8e8e0c744a246378c6e0ce2235c70108d51bf64a5849d137e17aa2dcc945100214c42dc40db81b624f216ec2dd0dfa2512444cbb1178d0bce49e8ac705e51416282888880f70d8403d448f8432123a4b8c5bf114e25ae30889e90c291dd64a485b309590b963b88775046504164a1891704660fdc2c484268207040c08282e506c1259e40d86f310e125964a2813913620c02370c8fd087117661ea86e0814f08c4053802e8b4b176428a44c39282133c261418b8252062a059c0b312c506e649f824b0b4906d60da81b912a9258e04185a692c3027404f823092bf338c6a88cf31a860cec4aec6d91a69256e043894c92b324fc0b2892e92a71a9c448827492a3162c2c4823281e701d434940f181e225ec079494f8b8616aa4a6c35713620d52096c12d0ba520d63728834926f24dc4a4493b810e0d5a49cc04701e9153e4a488e3103624da0a9c94702a6153a03ac075127924be49f8469125d24de2e989df0b2d24ce3e086f31263000c1b38234925f00f40c0492d8f7608da495c087128124a64888940924f1b942ed492591ca2362491c7fb07812486411870a842725041098973041d247e094825103dd1c2e37f870a923309a448c8940923b229c15e491b8dfe176a48cc087041520f640d88fd11b11ca641e8027017a08d20eec9450a7232420a4c7290292077411b483d81fe01f407b46b38d6620f20ddc94b03be0d3a0d9cb6d16de06cc0dd823492230ecc440c08706a1019e0c080670b4920b6081810512a9031e063823485e7053417947f58b06177c296874a8a7b096411b43198d5a1c2a13bc87f16b624f413b8ac70a7a118443383188bff17fc4168881192e32a464887f48f9b17fc3e64691905a1a4219cc881105a0ce2283c5ff0a0d0976416825c8c9721fc3254511904e1442149c87f104e21b41498c7c861f209c187450d90fe21b42868bde8637209c18d4663904e198a15fc87f057d0a3643f828c82db21b443f816c814b21fc052450990fe21b4284450b90fe21b4285430d90da209c43f830c921721b443f853c921321b443f850d17b1241e43f886d06310c1643f886d06090bce43f886d05e50a0643f886d050119560058654858321fc413886d058114d62ff8534886317fc21846498bfe1922287c5ff0a1d1a5e44086968d2b220434a433b905a0cea19fc82d19f20cfa482c8811a491b664408d2681b324f4051839301b1132e36c8946875f132c23d83af04de0bea481c93d020200e406e4901828a16aa47cc231056e0a9c1a84487890e250a47bc16902ce24fa475c17502ee08c2473c45f179523861d3838491bb08dc37986df10dd22a6454844c81b7036c4b480d891af1b8c0e945c58b8e27bc2e248d58ed61db411945b191c616c2469c0a301ed234649f85e113be1392466c48502e6113245dc9450a62229c2e742cd859a0b4411844039296132420148b99282133c0a3820c9167038c2db81f69163206c379859c8483250c0b88261048122be36a82368a3f250c13180a10a3d22ae436887f060a157c23048a1889e271c228489d84a2035244dc7fb0fb9225e03a84b081af24f406b897101b5223e039821b03ed222e4a1842b0afa160c1fb488998e6251464a8c97110f0c4c63d8c5d18c9221637b86fb046506160578249030921ae1678653872a0fce1f98388801721fc329888516b6220c435800a910b0afc0054883835a2d1a440cd1f0c02348243fcb0d01c62c3a436c2771279209e413894690d70a3405248678abe2d2242ec9470aae1f042794043808600c4017485b873e0e422c2c945068e05f41d2414d95da041c5754133829a04cc11945818b0216141194859809a215e019802e835f07740d785c6847b250c0b88267047901e644b894880df01e4037484f85b2210e1d384fc8feb329c65e8ccf0fe916c640d8594862f0c5c11a42b1927e18742d882b113a21782404c94304c22022420c61d046d20f630f861285032b1c1404341807e035213bc341007e09da41dcc6518f518ee5b6863b16dd06b65b681ad16dd20e666b836d19b120de6988d3e8e271c4c1a3483585160d6a419c3ab091303e405e836082ab335c2448cd882a705540a985c4906310ec0ab84b083a71b2c2ed41d183a2074c118407b80f6026a417c9450b7227d41a3482d99f61aec67e482798461b6461248218dae20ea40cc36101ad1fd6345869f0d2233cc34a833b0fe9108e3dd8422902f16d443d857a902b16dc49f48138aaa08ca2d0c5a104651b7611b836f0dba1e9a407cccf19c501be03785a68297047c08d813702951e5e16c8796901b093c118480982e208e2402c04f0dd1200e4a283a5046e1b742de47ff8b3204ec2cd47f782ba08d23fac6991a4e1f3469a87f19a8635423efc3ad09f91f3629a850f04e618fc17f841106451e961c589b7070d1c965cd8bb08e471c8c4f7872489cf) (ReplayFast.packedGroup 6 0xd1a537c839046a29b666b836719b129ae0eb85aa8bc31d842f04a4f88c2219c19c493199ae336441c893102a9048e09e8122948f1b5c2584a2392921b5452349718d9e1b8c2ed462b8c5625c24eac36d0469272626884c9087126fe36784b0934f18ac319823691c304a44df422b977a08ac5df45ab825216aa43fc3270509095e12b823690db0cac3b388e0894b269c11b403180621292420ccd706c633620d1c1e5034621ba413c945068e27542de46d98692140a31fc63f082117fe193884e85e7288c1794339949e288c42043379392288c52786d90672209c436887f066e33b2232c9c908ca17fa13bca23149e09da455ca4f144622aa3e6c4650f9918364e4860c8527293c51186d9052514365118a4f0a1919d64e48674883f272420f416d944605b2284ca23149e1422285ca23149e142a186c9c9149e288c36c830c9217288c48549099446293c48449079446293c483430594460c12140ca230501118652784608cab293c32a400b949e002c5c88ba4858327245278a230db20b02139c46504e51046232841094d327246534a67949e2e3a532ca4f1719298e4e48ca8934f251436f873113aa0d1a4c1c52d0b9d21ce3738872894b0104017438f929612944d3849c870f0e1c4c1838e90e316fc43d8870806f00dc5044a618756106252fc45f174d2976003895494b7238c4a34a598b5e26aa290c5210a2d181e30382ca94af252c472899694ab13a436b859687630ec417d4a538dae286a091c1230b5526864a5876713412946638874718e511962328940845b2edc29d422984522502115c22d045608d2527cb83039e2e12526c4690dd5239e4a08ba9176a239a0e7c1cf128128be1ca8a2e94970a94118488b8d6a222a3e2c7d10f8a10ea524c95d1a851c0e381870504650dc61b8843a948f252443c85968eb305ac3ac4a458c121442521c945114e1b7c3828a418a5e0d1a51fc94910f224da51ec13d046928ee36f834694730e9c4bcc35912f20d6a51bcb9308be2e6c4444a3584c6059c12580a1048509060e789ed048128ce07185d294630eb40518388945f0eb41c6c0a3071928b65118ad7029a0c12515c07908a128a62648548944f251424282d905f928961798a23956202c45594a21973a2ec44f149e5810e279250fc92118fd246e3b8891a943b028c1c54645846202141a846438c8619141194a1b928e1f8c21d49f988d21142438c86f13f221c250cc0e30959285e0b7817306650e861d08a1587260e22509c16b02ca0cca29ec3670f7614f2440c4cf1101284615484cf1221283e4a186470ae128361658bc717b9282e49e80d701ba1fa444b42cb8db20b2a288c6d90a210be636c82f88cbb1b6432e42878db20a1a40cc93d00ce206229ec53d0469282605b804b005d106e0a3841a80ab0d6c02a83509403252c47487610b2914166408504878f252c3b383c692fb252c48b87730b1920260ec832f010601b23c3c54119850f2e1d283cb0a3a1c8a3c0c1570f0a1e040a44241928609044be8808862f1e1c50083168c832db43208b6e940f14c435a817c93c7117c5e3475b8bae278c3ad47878f0e1e142bd49d18e0a14bc2e743178f0e1e1425640bf990e322405f83168bc3238c41e459b8bc227442cd49fb8a3e25024fbc0e310360f3a351c6a30d52255a4fac21100ca082a4f9c47d083527be48b83f71079007e039801e93cb098c10549e388d224fa4efc8250865275e10e821712a925be4a082190282084a09cc945060e25bc09c49cf87ee109a4e6c6a10d5e15f225bcc87096e3222174c93d01fe0ba210ac215043213c24e5c08707560d4236ccbeb04aa2fa2052c6d9014a26745b140a5814a2dea4cecb6d16de26745ad49c9993e0cac64e49c5929216dc36b89c38af6280425649c1848e02e40b38572937f07241eb8900937724fc01f8251031126de1c88397072625520d5c7010a2d069e0b58858813725242e989f10b3901662bf85830465015e0d581a712a900b602b8059005a026a013c3ab004d26d65a4853f127e2ddc5bc81ad13672d6c289442f90ca34f21e6c943015e092c4a1842f079926c636580e10bb526be12e861999be33842a08cc30c31187649f861d0b66166a11dc943049202bc11d49ad815e21aa457c94911c61bcc44e854f0b6622ba11ec943017208f232bc65717522ed24d5c94911ca12b24d4c7e30ece1f724bdc24903aa090a34bc011002e0adc15283a706a11a5619288e08d231a4434b433f867e1a5a187c33f0d290b2e165830e857f0afc5bd46d9814a2df234bc6d90d2d0c8636c8d3686370c6c413832118dd24d618d8c6a92430c6c634433b99ea0cea316c94702aa18c4316853684ab095449e47318e622512458c11d12f50c6608b8318913b22c44a44753849202bc0b8875290b3027c42c451b927a146428d889d127d235e37b88d6919f0e9c163838c8b6316c44a547778d96251a337c66f12851b1e36389428d571ddc35546bd8c8a155435e46f19296238c40d88ce85a72074378403585a600d21a6c34d1291241602589048ecb1dec49045a58a3216922e2c5c5128d17362e689428ddb1d9437648b789d222dc2504291899624d4148453f8c9614fa4d2c2631281268e47e8578934323a42bb499987aa0f5c11849978c8e15d24c9c94b097612724c7c8e3129526360b3893e9317)))) (q (q (ReplayFast.packedGroup 6 0x3664dc848108ee073412886d70146069c1d689c701b2238c0798a8b09560d8c24989b7042e097c0fb827902f205ea06cc3ad1372069c051848108ee073412886d7097e036450988ff0bf6264c4db80f306c6085c12f885881b3073436b846d00f2119c06c80f309d221cc2518203066503660e684bf105a09441c784e914a61ccc18b80e303ee03644eb417b82f611b2545c1cd123e07c41998217043a26da4e3c1cd07ba12ec19988fe90b307dc0bc8278840704a4535820303e90e3e0e6891f06660e3a2fdc9b909d2238c4398993088e216223dc1e30bf511d6294834681b711f44a2847b08ea271c4a0893d0fc61b5c49f8251039a238457d80f3064e12a41fd86b9151619a4118816b06c6036a585c46d00f211a440b814896130f7425d882f8692258a3cac7af0f29200e4a283a5100614a4417419d833a08da583c94302ce19722d0c7630b410d8e257836281b7037406d803f06f210742274b0582ca16aa385c7110e1608ca581c93300060d6a314c30f0c51066e03c84690b2e12b40cd81489603001c4ab478180f211a44e8887b0f012bfe40e86ca91c30594470493b899224ea57ec2330e2216bc2564afb89d2238c37e4af9928a1b9c3fd840115f1206605e881895f322c41194af78efe2502439c4e911c61272191c8fd10e50bfe17f8322893f09ac04383ab093d18a619d87f08c4f189c314895695eb0a042894af398fe2bc664a8a6695df00f41ca80d486c712ac41641b586da0d8c0da4aed853e0d4a575c40115d52b565c98b9b0ada2b52575c6ed12a12ba66688ce295c3021c07c4a5f8ade159a0dbcb6d036e2dba4ecc533157a29a429c8c730c15142e5c9850b148a297c0b045c98fc6286c4ec85c8957f2db44d38b6e88330e9c20c4a638a4a184a4d8c6ff023226c232ec94303aa08ea18dc65d06350a1e143831a8cc719743314315850e198a139c27306290bfe13982fe8ceb298c33a4a9594c632f2533ca6319750afe15f8a66814b029453342f997c60be2532cb7914c9134626889409527251c3f188308b031be42c049ef8ee627ba10ac21512812a16570894094fb29f44a145578aae251a52ac1c9157d291e5238946946b2a544a54a15942a250a11cc647047125c640e897094532a4c4a344bf897e252a510ca291281077e0ef8a3493a301e452a4317862e252220ec46900f210741fc48b193a22512404c12511610c6608983188ea7071c3a943df8c020f7a04ec09d10111fd637d87f4927328844a04609950a251a288c6090a2124263f1889a91a720b44694523820224e228bc5230a2d23fe03885fa820f014c08380f485a3095412585ca806f0b4401b415f927e057c36041619212144201bc161006d163e47f858e95cf0c9c50e4ae5978e181a510cba9144114361fb85e085971434165473d8e8a14a439e47f19a7a2524695848d0fe11186230856c8c13142422f860894bb14ac307453d81fe040429e49699082297429b45a3830e25a42d149b5936a2992534cc9314d12b8e399854714392b86262832713960a9c1d58087145207840f1856f0ace23e2558c3b3156106d60da823484b3021c540805304b1155e2ab87c10b8909664a283510e520a2c12c83a5068d2b7e474894a8e8f1d1c28841898312038c25644f9977a13e45df438d87560e3256ec3ab127503c6043826b01e1278e4f18940943b0eac50e4adb8642350a3a3caa50c110776534874703b92b6663d8abc95ab250422f8bc68b0320042c089a895a7335c66c8ad186c60dac4aa487f9296131443f4acf8ade2982566cbe105f12b2e12780e89593352c43e8d4c958b0db429e4ac396ee299219ec33d041d191615b8644958312ac2534ab1865e2ac203ec07d06da0d4a55fc12912012af66488a68957709ac15d4653858e194a179c28d014a299c5d0822d173a0bcc55cc51308c12ade0eb81d904612ad601d805d12992ace19388429563020c1a84aaf933e0832556c9410392050c2a449898ade258a3e6cc950cee298c4bb8cbb0d32333c3e641f183e226240f94aab88c22e72554c05b017a123a553c6b513092a9623086048a9b335c66c88390a7910462a684109547319c63d453d8f8214f2550c605148907fe6488a69196d07f60fe81ff06a1291e4718a46953f1bcc43747cd92be1f32277cccb0f150d6e1ad8357053e13ba54ecbdd0595031e2308b9d176101561ad8055018d2a6e15283509533021c2b34a97854a0a2254ac4bd095612823f8c69912ba1fc43e64a938dae238c4184a919a9621f46a64a8f84d224644a0899f010e0832546c0a310d52a2e19685d8951314a43094a8783ca10ea542ccb9199632b430c4a8380fa03e201ac04b013e00d2074c059046614b407446d98db208c2540c08701e129fe05082490ae506ae29181aa94fb016450ac6b5090e27ac21549a5862631722f5c39712a912fe25f84ab0bd51836305860c8d971b2c493446388c61ee42e84997873e285231bc94b11d2265a114cbbd04522efa2c7c6b70b1d08e64a181cf134a08e219bc337061a330c2a0863694f71dbc2784a7991ea15e253bc1c7128127964f2894094eb0c9c1ca87568ab3156c11b85250ab10d3e193834e89e71b5c279418d929208dc379818d09e9293e5ad8a4e804f009c24fc0bd093d293e4858a4e84b7096c1214a7390161fe42074a719092) (q (ReplayFast.packedGroup 6 0x73426484a90ede12ec0b9804f00860264278428f89621a7c19384cb01a21804147858712820c9c4a488950fc618043a984c909521df425d877504f209343eb86ff02b61732258c69f07ba024c33482d9072a085419983a70721056e256815b09611a7e06883270efe2502147c949112a18ac2d6828f0c87100c4a0462b93fa1da4070846b055918a63ba82788c1b058c4fc45cb8d4a190c2e546099736222454e45fb88d20b120cbc53f0abe2b0a061c0230185030605081968133026406083088bb30ecc540458582d211322c0c485119a099c2264311881213c4061c0c306b50b9e024831112c90346068893c84cf05bc1184215809e1bba068c0d1128106661d38390832f05c4133897a81a3160416c8521099607344a488e3112a03cc0cb86010126125c1ee8491079e19a407185b703de0e9c2548391097603440b98980832f0b642428197142e11320cbc949112a238c0e685810fc60b6429084cb090a113422b88cd02de0b9c2a7858510f613241d384a9046228a413c8091115e1be451389790006065c0cc80c30429161644a88e30fc6245c41e864f0c9a11ac3908aff0a3214322c0c2d9156514f632386a5095d14863b3832b1085140e41488d689b715dc5028574897f028c135808707561ca2257c5cb13b615f217ccbc705f112964908af28947252c48b89a088eb24f45638a2c8893325433a44479a5631744ec83cd152a1824667868b0d3e18a221fc6d70e410b2e165894487fb24fc128892e85ab0b5454b43cd928a31c429c860c87470b3c53a439387260e8c1c543c199b20dac4b4420180e208021c7c395119d0dd615b896286272514639831315b10d8e1d580a307150cee167875a85d72434353857c84e709cc1754323800618cc0df430d80be2522169c39310b50b2e1d28474830f0b74227405f80be061c22283dd07b62b3a160c3270581063e35c866909b5061e0c3805f127a0c9c165893f04a2058c21f8779031e027435c42cb875613f20c7c93f031e1d220c3c05f030e11141ee83db159d0b0e5d482ca830f24f4161894100be0c9c19d840b089210fc18683ab05c20c9c17186db1036213c4a284c90efa061c02985310a522a04379897315ce028c19183570a8a14f407a41878f1224fc0bc8187064e1324427894505ba25c43be840115ce028c57185450aaa1d8c16982ef07ce16143cc826904b1061e12884a90d7229ac09485c3111e061c26e896a86770eac27e430d864e13243be86d710621aec57342ef85161b9c4e542d380b225143b18233140e14841d284a4858724f44a0805f064e24fc47084a90d72176456742c1875624ea144c54715cd09e641881490875080617089890d71017e02f893d0402111449f809d120a12ea10dc945074a1cc429383ba840324f402f8485128a1be449f81630fc61b5c4a081cd011e132419384a915f60a141fd86b9148e10ec40d8781089d07ee66f833a831f04a40c7818681db223443a859681b30b3c526408f8252048202fc40b127e24f44a0805f11e605e407689b900be24fc49e894111e61f8c36b85c90e721e6c3a6807501b20c9c03a808f0a0605ac0b286690462078c26d40ed928a2bac4a282d30df2100439c874d0ec608cc57c81ab0a5e03b42648327140e05f413480a3075609620dac0a312d905ee35a8a5c82f3250c0b383cc81db25141d28a43046d03660d380d903c612ea06cc3dd07b6069c4b08b08811f23cc3f186d71616023c2d7846a811f11b403c831680bf250449e893f01b2017c49f893d04a225040e686d701b21324193877d01e6134c25483a7011e206c12881cd0dae13243be80f309a61f8c5148a5302f6124407682510dae06d2076c46d02d6059436c408f874e26e424084c9064e1df425481cd146a100c3bf8a53095e0f6c1ee8447087a12ec0bc866900fe010c11a836706b5017e047881b160e245c4a282d30df209440e686d709920c9c3be80f309a612a43f18a2914a6066c02f849101da05ac0b2844904620a2414e832701460eac49d890313a9017e40d8945064e2c1c0e6825108160fec48f81ef07b61114223805f0cd2038c126885701360fdc029887b11b20e9453840ed960e245c12881cd09a612a419384c9089e0df41c186b904a604a4535858103ee07ec1008728811f251437c86d709920c9c3be80f3095224fc58381cd04a21f8c2058a3508061dfc41884af07b60f742228447087a12ec334803310ae03540c18a0b00a60e4c1ba80e5011e18ac4aa83a501da16e412c4203926a31fa0dac07913a22864379888f160505ee12881cd09a6206c47184c90dae247c0f781f101c6286410d809b00f221f449986f30006123c14f82c305de0d6c24b834902d611b20bcc93f129a02f41b68235036a036e01c818281b324fc49e8b070a822d2414680a500162e4c5cf86571282117c06d8d5916b62d8c2058cad02f224fc49e80d9128105e64a28c710a721be416987fb0dce2ea41e083fd117622c45638bb500a61cfc56b8a2d179605340ef80a314ca09dc5e98a370c0a2b3454e8a45063624d463386710a0a31ec20f8a67157a19ec65b8cd119c605ec0bc89170a1905e65d4853908be07345c987e30dae360c37e8ac7195a24fc1288b4909d203cc4188d2b15de2afc1878c5d061a1fc4160817882f7028c222844710ae271a0bccce10675) (ReplayFast.packedGroup 6 0x25141d382b287d31dd41f48596847f16b411f491182c61142477c01700220d24264835091db01e422748df9586157c4da48d182ce179c4a148cf96b624fc5a3855f157122ee366892686ab0a2c373835480c72504247823503ea018c10943698c9a0da21afc87d153905264a387e31292238c44a8a531452052202dc08906be016a180c941010e016a14dc647124904e609c8301008e013411a829b0461227e017894481b7036c11a431185ae0c420c4c0790311114e2f3845291271e7c11b40838106169a1b8c8e50ee620f2181c30306e10f8644983e0911f1be44d44889899224421e5c6f9079522060298531056517e615b888084ab038c12a803f0bf2060243eca250c962d8c561893890b7133c25488e111f1216603c83ce854f0a9c44048138656028c1ca85808e73143c39c42b1927e175c15841e383c623fa3fbc4a911c21ae2358c6b107e906a64268d3c831324fc0d4803903111fc623f83d308a91fb63db8ad10f7e2c021e0c3c119ad11e60b184790fcb117422847df87560adc27e47c78b5e204a3d3c2dd0e4d1e5e07f8a8282c32ea40b04561900e15843d345a38b4624fa3c0cad7029a242a2bfc57f0b991dbe62e83cc8e73192431f82fe8dfb251c3b4873887330e6449e41b38366157c49f46f5928204fc2a446e189a2250404380bc8d53252c47e897c8d3f0d5c1dc85ce8b031d9c1d5838a8a3f250c12481c70a3d142e563893d15ae05342854405972625045d4845f15410f863f288ee861702c405783f4861323ac53f42e78a3a2342017c2d9005d026604c8948851f225421f415d9296238c0ae421587ee1c220fec6f912110576356857481770c0405d82fc812f252436a8a3e805f00bc49e84b1128101261fb8574805f24f44a48581005e025c4a081fd0a02134402482a5155a1e5a024c5811296012430081fd0ece05720fec02f127a028c435415d929216044a588e3012e15d40e78941074e00bc24286d7112a1b841e7854f05ce289c14780e310fa123c0fe807f06121dbc09f815c809300bc2c0893d1296012410a89410952252440d889506160f3c19284048617252444a83e0851f0c2c14745818b0224f2315c41f0ced180e25d877e8b0300bc2c083db07ba16722c0c02f00920e9c193839507222a5c05485808b3b0e9c19382668b0b25242d6881f095913d644f86a289970d3411b402f805e24f21f0c949152e27dc37a4311834e08c2017c949112a00bc3f186d7055a025c18883e1074e0c9c1ed83dd0cd20e4404e817309762824064809312810c464a5852106210f864a48895005e1f8c36b82ad012e0f840248327152e02742c043e192961484188c94b12921b5c28086f10a9e206c42489b107ed00be4a488950dae025c2428ab31086252c19583250652238c0b983e10c0215e44a084d1005e210c19283d7062100be2288aad005d0f8642183250652160216ac6a90d3d0abe4a485b310f613d2147c29f060d05be3158278816b1d7447687ad14a5025e49e82d502de02d44a5891713da025a0cbca25032d025e04b860112960cac16c84851292238c2d888950dae250449b832909a221340b98451155a00be04b832902e60e9c16c84850cd20adc3cb83df009e00bc37483e10c060abc147416f85aa0b6424288cd089a05bc15b42d5927a02d44a5891705b2210a0a4c6d711c610fc0a485190d5a1dd205ac327127a252444a82d507ba0f6c4a480b50f8e1f5c16c83a704ce1b5c3908603013a05cc50484ba85ab24f416c8485089a0b5404e858085ab285c02482d4816b0b640248327083202d405b84bb05aa1602202c0e30de90f4603c8456813323cc04c43c792921bcc2ce8a230809012616c8048852b252444a85b7079d06464a58647122e0f1a04cc949112a2712049c3a700a2021c135856f01f9012649e894107a201240c889491392024c04c8aad0f2d026604c83d1009206444a5894911c6180426589370872250442689c901260a4414a83e1155a0f7a0c8c0990a42252a0aec19102b90f4649e8099129627b44a484cb0a9e245c02485210b62134442683d10146194a1e8c09305220a541f08aad07bd0ec626683b086230e9c33488430ca60fcc19482b7073205cc027802f07a20acc30183f883fb1bc44e481cf00b5030e4a5864711d2136a016c48f005a08d2024c941009212c449e40498132252c2c281cf0dfa250426589490a9e1b6440d889510fa0f3c0718049013224f4290894a80931b844e4893d02420e9c24284a900920bf4048858080930e9c024804f056e08c41888aa9018602444c881fd032201fc3fb4585890a16143c0479789520854118478181321bf44a584cb1292153c47186f11036164c42589df11aa1e5c239475b929222542d68825079d1bf604c894b090a245c466844d02de0adc421893c8ddf09ac4a0469f8fda1a7a370c7f50a060fda36cc94b0ec21b8234fc90d11be09d2156c70105590d0e55a8234861308d41a180490611099e3348395072105ce0b9826681330c9c04c44b180a209ac2ec40d19ab2143a04cc93d01a20f74049809900a2258455d894081a303443bf894083b30764036407380e60372238c58b0b121c2a18ec2d90fbd026649e809905b22aca147c3890ad60e5c1fc871f08e20c74180402d80e600b204cc69f07ba024c33482d9090a0e9c14782691282))) (q (ReplayFast.packedGroup 6 0xc9c18e42bb8d6a09a415d8940882f131420b449981720ae224bc93d112a1b5c3b3849707320cac4278395128a0fe428c83c911a9125e3b3832b143a24f2248c519051d11b64a5881b14ad0a5e16e8296887f047c08d893f00f6147427244198a4a18841b2437d85ae11321bac1cd03e9095e31d8257036506160ea818486b7165c49b8079122224fa1a6c07908d90b9617283be82bb252c3b5815c868f0b8c018433985c62412191c74507750c6616c841885fb252c3b3815c85ef1f8c21f40d58b8e01d406a42b3805e0df449f41d3910a074a150c89d046d082e557820a85330a6449e894314ee09244fd42998e0a245c2c582fd128d0a5e2ef874a852324fc3a8859884ff0b7c466424b899e19120f8c3d70899078e29888a70785002645180088387200444741c192960f4c43f419f874e0d6a004c80b001106564a588d50c6d056e14588290341029e49782b2811b28944b6408b91560ce449f408388be2502035c849108a0f9a031c9490dae225404683f880bf0f741ed8669014e298403580a700be022c1ee83db0cd2252436b88e30922126424a84970c021f8c37f86f90fae25141d687c50e6620c403a8083062224fc04c889507d212b40ad800304fe236441e8ab507b2018a053c3dd092e1ae40f189408117022c12684bb07ba0f6c334849906e9022e1268071097501ae1ee83db0cd201ac35c82b880d712a44a0405f892e12641ee83db0cd2017c4a481950d76291c03a85a7010a250202fc3dd07b619a424b805f07ba0f6c33482b880bf06541ee83db046209341ca86bb0cd2252436b81c30d76252436b88e3106215141ca83dd07b619a424c8601011a01ac01f86bb0dae20c447580a700be0fc4314405f927e1aec36b824b0486067c0cd803f0dae06040dc806701c6022c256809b069a1c6c38e845110f6017c0728831052208dc14b81c1064501ae4a1803f12921aec52380750dae238c418854507ba0f6c118824d072a19a42488499092a125c300893f0eb2215c0cd806b03e2100409983470632235c1458929128907c635d89490dae238c41886010a8a24fc0cd8943007e291c03a839507ba0f6c33484910932125c03584010aaa191c11981f111c60c6446b8849128a0eac46c82d90ad107c62e983ab04aa15a450741c3851e1c84393893f00f222443ac803310ae114424c83dd07b619a449f82a112921aec52380750dae238c4188545072a0e5c30080ed0922125424b806b101210042aa8647074a08cc4a2831905ee11dc2408569106a236447d87ec832b0eac1c8408d9292225428e88ae80d724fc4a481f104fa060c046806b0136065422886f300be039419182910532070a29ec84f128914ee4918944857f0afc5b680a5051a2d245a3899b16dd0e6e4a387ef07350c0e181894682df05bc4a341398272251224fc49f1281140e163859c895f2bf44a44459920e21f21afc90706bd0b2e08e82ca86eb00341ba44478df20b741c244218ff625921ecc8fd0dc10efe40e88ba87070cac2c0437f8a7a250a0fec75d03f90df616485fa81db03b44a44379902e2522175c2eb12850da6452858e868f1d7c36542d594a6251a168c3d903c2240215ec925128509ee210894a8473178c1b4421591320b5205ac0b5128d081e16d880483f312bc4a141ed8ed6140a0e5c1cb11fd069e16f81a68343044c4d8418d84f6335a047c93d05c2023c254830882a717244a3408f85c60b841bf808f12961b6c25d84a91279023e047881b1291023e16c8945011e1dec3bb85fc811f023c3b38946811f24f416c8945114e24244a1891705c60b841be837f07060b7411c82d107ee15c43848379049e1ae410a89e713d224fc1df844709c21fdc0478b050b8604f443782bd10d207b41a387410e8606843a2873f0fce081c0fc87dd0e5a18444a38153031906864ab81a10dc218441b080530a6203d210ac379049e1ae408a8943122e0b441fb870905b22514453837d06fe0e0c082845904d22a04043821500a60f9c3fd8729027a2a3a1a3c5b9068e014c0438488888f0a2c37389ca86f30b44119825309521ae2168c2d9128a24244a185e50a2a0de41c1851b00ea12cc4a442399212250c48b82d9128a0dfc225844304720a2c37389cb0e12193c1fb87630a2a169401f84a90d821ae211cc44308960b644a288a71212250c48b8d5917a60b3c29c8c5d18e20b8c1be837906fe0e0c4b985e50a2a16944588ac7007e24fc5a487fb100228941468cc315ae26d4052814d06722e840058b9d0cae2edc29d8315159a19c44908c7f192a19d4168823915aa10144e387f7153a319c6c0844685a3021c49f870905a220624b9c943122e0b8c4b9824f0976252452d804892e708cc12984a90d71242616c89450faa242428189469213250c49e895104a612a435c42158dc608541774307939a250a17ec75d121100ae183802b05f9115e226899508ad1cbe4a4881b11ca1cba4b8c81b134525b652788ce809301244a5496b815a12ea26dc4db129525a616e88ec9117222c0b182dd090a1132445c6f91289172e4a187510b9516ee44589428b4316ec2d485a092cb0ee4051838a84f709ec66c489d8b6622724b1c163127d24e632388e50b2524be16c8944844b0d84112882c924b10ac4f58426923f073c32384d312811dd6356894a8b2b191c47285948567) (q (ReplayFast.packedGroup 6 0x2b34143418183020a1a213c427135a251c48b8813074618da213c51f128110765d088e688230b3c26c440592822ea422f865a87530a04325439f92822ea422f85a6863f2ea44a0800b08be196a18cc00b1742195a147cad7029a05b2107c02f12c5039640d858080af015c072820f06561d8449e826381460eac4a084c9010e1e244fa8728841f1d9c1d5832b09fa24f2072c0e5128609a446588c7041e0114213420f81ca250c3b6876b0ec50396131894080af015c46a820f1196231c23989c11281015e4a0832b0ed61db43b389ff1192083c147831f04a6231c46580450632078c49e894902c6002425486d70d72017c31a80ed089e23b41fd839f0752119c4e88a19095621dc02b80e5000e13ea0f1c5e303c50c664a283190172178c24341e38d6a078a18fc20f160e24f2147c93d0ece0cac14782530756027431a428f8ece0eac49e80a311aa0cac27e831f143a0b741cc8519051e2522107c20f04a61d9c2028a610d72027449e4405814624f21e6c4bd1581083e46a820f128a24fc3b688850a3224f41d1808d051e2522107c767041e24f217dc59b127d09de2e0843482670a3c0998a46841f0c9c427405780be0c9c1fd86d3095624fc02b8163137610742d141e989060bea046c7ef0fc62b9c49e40638c4a1862022c947008a02342c4858b076a24f43b384ad128a250426480b1064e18a4047894900c619342384063922e0ae402f8062811b12b44a28947016229840f689410f120b8c2648629064e33ac6568525114e021c0228949091a206c6ac808d013a24f2046c6b909760234253809903d224fc10788e10f1d02366388945059e14e462e8ba916b60afc005894108be196c5c98b9f176a2f2c3318671083e34ac17086b904a6016456b8277127a2b1c140814d061202345e98c65159a101449a83cd13b2141465c8625152a334467286190d16261c187825d12ba34c434d8d451aa2143c21882ff0822141c6a78d3f0c7234f43fb893f168e157c19b45259282159c0588a610f12149435c809d1279159e4a08087008a02c42c385890b160ed449e85a90a4a16b404e82310756159a2d6c9410992162c48b8001065a0f6c1fb84a709d223643b389468b5307344a044ad928e16a449e84ad0b12162c1da84ad0ee6245c4a486d711c60b54286879d123516a6058804512820c642c58589076a24f418c891709920c9c36086070516251c0d0805f07ee018a1b1c1ed0465018e46c84e907f50116022893c80a3014455d40458162018c4a0804511fa22fc26886c1051611c44a4406391fa02744a081cd117e2814268832707561b0414584ad06c6018c31a8a61129225141cc893f02ca0f745828a5505ba28a445385c30b1e0b2c46e4063864e22fc256836310d625244a28399128e28a40314349864e12fa022c8fd129202c41a482391282027419384d1117e094c043893f008a25142d488b507561ae44a3856b0c6a111c36b88310f9e1cc21a4c949118222d450287350b5a212c04d4045834e0d2201dc941010e09ac37a803b06c2011411a45cd84d209842e643318ece0cc2279c8f309e515f62c38917038512d62be89dd09691cbe4a488e510361cbc11b89f1101115c62b885ce8627251437c880283bb0c4c0ee8abc8eef1e8c13c475f807e146413e474b849e1ae23a4c017001e004c4a584bb0b79182e55e8a6914a2182a3a2c39503690d261d983488da71fd43ad82328ba31b4c2e887bb128d1cc64a283a50776229c29487308e83252447180ec8e6f0f742d544a39296064450284a28e5b25242d78736855f252444a82ae8e4f0eac07b421f843e2502390ccd70f6e336238ecc73128a0df433889a5124103f623b87e4808b011407e471b84de0bea06fc1010072037a0c2c185128501b60e8806c8e13206c4a4470587560c941c246078ece251a0efcb5b0abe16820c0c8e71599039625c895508aa03942d140679292019c0c08933146502365c9864b16b62d8c46f8a37153a181c5e9860503be233a03fc08d0c0900ee4a0807f0076084224ac60109a2125413d46e189a2279236dc60d03ed1b2e52c894887a325241e88457102a17f2335c2a50d9109de56b893d029a09da333c9450dce229c458429b90360a6a1bec6670cd6294463f427f8d9609fc1be8015156d0d26118834915350df6242837c854b0ecc04382a511dd144e51285128d97003c00b8ab68d830c9c4e546a9924219c463f841f0f9919b64a486d310f21372320c9e3153918ee14586e31562251231ac6b909f918be14089b28b432d8c56144dd89ba252208ac111022a046432685a08207206c35440d5928e10ec3f780d481f3040c07c4629864e0bba306c075096506ee300881b037517f64e189488bf7097c46945c987160e4c2f5444192861ad422045bd92961b241a745b9928e1d7421d45a7976a2f2a02ec94518e214e456c403b807601741ab459f96da2dbc317863512ad16764a486fd095d1666471894684af190412b42c9890a0b243064417882e252a2c7c87b0b7e101a2c0c4d10992164a191c527064515c609b85bc8ad311f416c844c8a13050c3a442e5846611ac17244dd8b2e27842cf442d8a12117c303442988161152081c103085210b4416422996de2db45de8bbf045219b426e42918b6e0a42292c94102862882272c7670de1131626788f8895b) (ReplayFast.packedGroup 6 0x1d5c23c820d072e0892053c1630446034a027c4cf128a029c15483a7009e1912325c6ef0c9507a626681e88e131c244a2469f874e081c322461d89da1c8434f446598e2319463d8cc30a4a287c144841f199e34ac661868912ee119469589490a4e12dc548861c8e2f021c1d58a5e8e130e9451d82368def0e541c6469f8c4e18b230ec54d0c390a26638894504060a221aac3270656030a0a3c94506aa1a7a049c147150a12fc195809283bb319c63d81dc843f2efc10f8bbc817f008c01080be896f046c08e84b68cdb049c09584b68a4f006400d80be832324f4107852705b219b44a587090322251a336c0371085149e0298941127a03c42988944851314e4578427f889a28ac300866c841f24f4107827f01461de4530427f8512149c107893d0512058c0d3827e8a4f24fc017894684ff09fc1ed8ab68513251c4a2893d0dda14bc20080e1051208ca09bc7e7083904d609b81350e3d0b2616e856a85671dc45d8420f927a014c4a389410566083c4a2852701e224f2159c941127a014c15985ff128a14c4078420f890a00bc107893f0bfe1b5c3f182c88567251c37b8947056624f41a789408def24fc04c434f8992014c07883270f9e15f424d84a909750ace4a08947127a014c4a282b3128a251c3f186d711e61d743ca86f30ded0ace159805f127a00bc49f87e30dae23cc2648485069e0c9c3a482d90e2d0ace10786d711e60d341bc82b28def00bc49f848505b21bda159c02f127e083c3f186d706620acc445834d04f11c5e300878f06b60214379885d12990b2609b81350e2e0b2438f471785921e9c515440f8e2e10742074289928e155437e82888f9f0b8c37447cd929623f4500478f89761ae4374472d9292207c396446188c20b9a3c6c60b196d1dee323894a8c332ea430c89408ee312f44418aaa824304a409046a9881a10c456686a88e8f04c42d143718c8e245c1b8474585b219d2162c2d905891ce655e856c8e6f080c2c043b198ca0ec230ccaab0c311cd65558460844f2e6c11343b18a7e0ec2398c94b11aa030a30ec6990c391cbe3b680c287c714fc1f1471b86561f7448b832712951c0e4a5881b084d1bde22b860106b51b9608e812502561cba21bc6f7086d08f65ad8417121608f2371c4eb00ae2362369c3d3153e252235fc9411752117c3a3458195e2221c2c0460988be182230ec95f0e7118665d882e788be283212ecb930c31018e031825c81ff0eac540407b927e225430e807b05ce08da039c93d01fe01ca2a0c5411986332a355c0f512811a2e4a1858714290846134821089c7251423e84e28ceb121422b450998ca142231dc949103a174a158c93f0d4a0ac22d4c399071115d600786c9024114ce63385328233251441486e3022e251c02b811880c7018c4a34559805e081c49f4451928a229c520441b88fe106a21bc6cd0d5505a60b488d1127d02fe05f897483bf12b40ef8b48882f2d6c2d4425784ae2a921f1cce3199e0ec6578858114a231ea1cec3ad0a45090e0b3824704850e6e35a85d70ab10d5e264832706ad0c060bb8042847b2aac43384bc82e71d9c4a580570656105a069c6b9086d024e2ba81cf0f1900de01b826b128100de31d80371282251c11e802f127e0ca41928173090a0b64193894b0656245c4f6844d0762114423c894908ce238c2d8849506022ab44eb856f0126034c1f940378c9625044a3823d005e24fc194832502e6121416c832712960724270863b0ade0c440498037122e0fcc226845101a60f7c23383e3073a0e6a325c941010e1e344cf88b88c77251c11e802f127e0ca4192832b0c76081c49e463b928208c455689c9129112b62568ac314ca2674289463989d223942504629948a06cc552461988c22834283845f0535185e3f987e10fb91366552888309b1181e422884b0c2d181644a88208b8f251c47985c682f717940bd45ad821e25143818982851f24fc44a828e8aa302e412144e385520ecc16b44138aa201ea206c4f311cd0b5e4a282d709c608c21dbc51315490c4e1db871a851f146414742d1928a1fec189429b974e2a92117c8ed082628aa113cbb105f1088e09482d08443244c1138223044208bc206829a85030a045618a65133a2bd22d4c3a916c629940ef859b96922bd22cac4bd1556157c5a441818caa0602218c4e509e6195c473843082db0ea40b64581992e299a2b6cc971529159e64b867486fb24d41be453f926a3202292c92106f914264908c808a0f2f2454e42bf857e2e7a282c2bf1741002e15f800a814b02945cf44f3814a2e82272c0a50015022e045856c89b3022c30244bd81162e72256ca250a7d1166512864a85030a0429f442d88b210b20e9c4c90c51046608c81d28587116416144ab89e6251a163c2c70e89120e0b28736889f25c44a5434f869e252a21ac6e50c75040e081894a884f24e44a5441d91e2254a0aec11702b90efe272894a868f16544a5430189a20c02165c11b059504564128114863f072428440b7816e0d1a18cc6ff0ee20efa148c6f911350a3e49f86a5052103c61d580f0850f109c4a182870bae289432580a517a62b1c14784271286245c18c428f86fe0a3c18f88df08690c66051886a850f0a1c51289b4850f2d2414680a5084e2f4c18c8287083a2b320c0c657030110d6143841d1599109e21386be8863))))) (q (q (q (ReplayFast.packedGroup 6 0x22c506434f95a609b429b4323864612b2166c395059a0e421a3c0a307390c8e44185a08643332c25b81fe81e30a0444180f0800f001c4a4418f85c21e240c7431384960bfa151cd3105450c0663889450a7219c202ecc5d00b90bee12a8d5105fe143c12542c586421a6a155c3211a890a9e4ae869a854725746a2428f99a2339213fcccf0d1109ae6678ce484c7195432d426189ca195a005c00b0cad09566c08534849f3604324424b9b0218fa112cd830a6908866c186488437360c31f420f922e252a0a3c94d028d082e30086d2801b003441740a7814e250a0ebc0110e2d0696087828e833b12d44a1419185be0c020b8c20b128105b62668312811703e4045415d83ae120a09bc11302b9048639b828881f312b425e40f78b361862078c16d1585032e20f867a81930e641ca8490818b317409b40a78d421ac2040c6ad0d95013e17d87ff0339001e0038947009e252c323898a809f029c19c8941138e029c04080c5000e2504053820f01020ce40b180a30dce013c4548333075613f422387fb0cea173a062c675128902060538941067209ac051800705b2251410786e7009e1ae4199808108f6031445383e6818b0ee44038421018a03da053c947127e0262049c2dd0df20e1a02ecc6500ba32da02dc88d0ba9013e0f0812080970b84382403b91da1e7a003c007128209840b887071279001e00389470131001e4a3893f02c625240038941007624f402d804b014e24f401d8941000e2524025847f121a245c36b8163103623943508679032203241eb83d5009e086c0f680930ba61374396835b00f20b7435c8255159503260b1847f08aa1d1403c894501261372053c0a70802016400081ed128a013c1eb8568814f24f401d8941000e252449f804b08fe1b5c40d88e50d6a10041fa85e511aa029c02f83d707aa0d1c027884d03da0d6c3a58762814f24fc23f84010bca23540b1881b08aa1d1403c894509ba07b44268763068e093c053409390a2211c53983e6809703c413580870096024c1d583d7082a17e2049c8b9010e09ac051872707560ebc0b184cf08fe1154233845d01f20894151841a80b724fc49e89490dae058c01d881b11ca250400384cf08fe191c371884d10c6217c2e984dd01c616bc03c85a3034a024c22a87f107ae0f5420a8195009e1a7c126852d04960ee41f34007807624f4003805b122e2a3202dc947019600ec064837f0bbe177435289410c8e23a4017873111aa132402281190b961af42aa89490b6e073402d40cb928e001c49e803b019224fc23480cb151907a636f873f0555001e4a3803b0192001c017894503da07a41e4805883d300ec06480070d4a191c220406b80161012003c94704c625144538b49007601ac4a488e50dae12b4656853918e2206c3a088091a5612346ac890d12260884675828d127e058c62e8d3d128224f45e98cc304d6028c1d581e9000e132445e81d314c21e243c840079b021aa466b8cd91072210453689310a6e0dac362800709721d1a131c221127a00dc427406b80d6251a12bc3dd0ae901ae4a4803b0192098c4a281ed00d6100402c406b8076098c4a281ed12921b5c40d87410c8e032447286e311f623d449f81630d8e13ec20e83ed12ae1fe4035872f04ad01ae36b803b103624f402f819100d60eec4b484dc84c708841aa884f1279095e3b18486844324fc064803b0c8e24f448b85870d8e25244a3881b0b0e245c32384a30ece032c36b805f044201e444584dd0c2e103a065c587122e191c25181c300be0b144a240c9928e026449e8257151a00ec4a482571ab224f449f8947195a2504675848d15ae0ea42728b49050213cc32b81ad096234f45e98c5d062a03246c0840d08ea2b3430c8464819324fc05183ab128e1b5c3cb808704d61c9c40d88e502c612c44a2805715ce0b04193808d088e155c2a980cb0192066c0334257929224fc4a0893d096200ec48b8647128e0efc3b3881b11ca25144a0893d0df21d3416a87e30dae017c0cd808f0dd5088e62e894518e214e4252421b8ab20adc427420d90020c8a0c9c7e30795060e5638780807700ec04c8946827f095c522413798ca0172069c3b9054d00ee01d8946810b243c09b403b927a00ec1d1894a807724f401d894112960c9c042874909521ae2042c3ab09f900ee4a486d711e6034c49f81630fc62504106894510021be401d8085011e2502042c1830c022024042813e83071f8c4a286f90b0e200438d894b09920a12042c7e30dae23cc3e9883080771f8c10689450df2034c2c388010e3625244a086d711e624fc0b1894b127a1d24047821b0c020f6c4048669027e00ec205843d010a1ba40198193030502161ed89450df213243f189490dae23cc25d86c9010a0d3c42e814680770f6c4a486ed0fc620042c386f90fba1da4047871b09921b5c479893d145612bc12684bb0d9202141d580bd0075086e4a489450dda1f8c40085870df21f743b4808f12961b5c479816311da22a42fe84af0b5e074c2d6413f827e102c10d420d92921b5c479893f02c6121410682dd0dfe1c04515859c841b252c4a087e3127e24f41d3848512921b5c47981630ab20b643a2813f097621740428356827f252436b88f3145609fc1bc889281a724fc4a5893d064e028c1d5894109922b84135808703d20d2405e8263027e) (ReplayFast.packedGroup 6 0x1c4a4809911e6100449f819d03422774006814706560cbc19689450f360b543ac83110ca20f740be41a1833a073c4a38099127e09e44a18949080223cc37e80ff010e132404282bd0b162bac4a880e10e16251400082d5051610d41d982e5034e0d4c03e84bb0eb20c441b384e4833b251c04c893f04f2250c0038949080223cc3f180ff010a06740d089dd028e251415281a7001a0cac197879b05aa12ec3ac865902f9068613c8085033a251c04c893f1286252420088f30dae1bf43f180ff010e132415e863d15d62544070870b128a00040de82d5051610d41d983110eb219641a9807d07ba078409189330c7505f61a68316801b251c04c893f04f2250c003808501fe252420089dd028e25140d3866b054a245c37e846b11e61b5c3f184c9093622244ad860107ba12ec145885d1012258400681a100ea08cc25585171259051e4a486fd08d623cc36b87e3010e132445386ed0466093428b852f02fa07a43a6885d0656051a0f4c7090de60e9411b83b30dbe07a42e8848b12760bd4178832f09760f42172c279057a1a2c058852281ff25244a3875d0dae054c3cc879d010e13243d887e30f3601d437e8279128610041b880ff05ca11c4235824d07661c6c3a4847b14960d72172c4cd01ff1004172409f954611fa042c279128609a435a80ff010a0a9426480870766027c2ec86c9008e24641088065099208441938342810b02144a441fb8242294457840b5861e07ea042c9470eba1f8c13c89430d6e1abc4f484010632021405a86fd0dae23cc4a882e508d616e4181851706de21d444685b50af511fe39c89a508fd12962578887094903fe4a480ff128a229c37c89470fc61b5c47983ab099209e44a186b504d2028c160832710ba096207fc27912861ad4134853b00a603fa2a0c99502fd07ee34c81fb0a810da648a83688a83292411285408627203c34c898704aa292418982fe8a8312d410d82fe86af20ec6618356813f09e44a1804d013e0aea29fcaa30a6b12c44d281fe8847108c4a341dd8f4a07741f9429182aa18b4544425b8ee625441484245848a096a299c0530a6220ca20dc83b128a14e43158223101e106a21ec395059e10f2296c22f09bb21342cb4279928227044a3893f0131020635d89470dae23a42a382790aaa1bec0408884887b1e0c3614357887a04741e4426b9986203c135883914da332c0d98356851f32b44a38625051e261c34889af09b9143e3108a628793330c6568947101e09ac1e4854c868702f41a144ef891a12d221eccad076220ec190ccad128e203c135832102a9031e0ef8b5b1216031a1cecad7082e2d6c3c080c7887a219c0634149928e1d9c3ad846b029109ce5748541051d091e12381670aa108ae1d8841f12ee1a6412a8273049612d41ce8a48827f02fc336822b027d106e4c381ff0a1d0b1620f8ccb101e25dc3c581fb0589034627780d0858b0a8c162841a81a32b6c34e825501a209ca287cccb0f160cfc26e4313896a092a162c2c50625137656d869d04aa0bfc068c24b096a034426e88368627095425a83128a0f20c41e344ff930e13ae52484b489cb048c11a44dd891a34b2005c2bf00151366282800a85cf0c8c282429b8e6a0b9c14d8506845702fc293822a893f25040e684c9093d0da63fe8368896f0d9c247439d930e203c135839d096d13364a287fb0ccd12c6299878c86af0d5c0ff422d845a1e1c25844c58b3e1ef455f40c598e2031225ec4ff13a6156a25bc5330f1a332a1b5ca491a550b0e29c81fe856703c4159429397260daa0b0c2c302c2319c149432388b20c8c0ef40d19aa60342127cd51049d08866a88220896b3544068444998ce14fa112cd59044909566ac825484ff112413f44b18ace09fa20fc41f04fd12be2248676894b159c33b4487889219ea116c5670cf503e607c822c89072aac116447f8c1615b223cc917070908a623c822886d711e41b5418f864e063a041c4790105101623e840487730ee44a5401389b201fa006c0130019075e00781d6834b044c0d24257802e095a23cc0f10b290c0618d830088cf060418044218c962d6a0dec94711e626fa0dbcb6d16de06dc0de43e398ce0f8a11ec23d0841104e30f8623082503c607881de88cb16fc4538125023a163c4b384d105dd0c36357895684bb0c3422b41ad83ae0eac04384c4810709740d6808288ab252c22a858c88c312040b6445d929623f440d88e30ec209ea155cd59055511565018576888f251c471854280570aa4015443d81f22ec21abc619107508a6230855f04522d241ab4425928a229c6a68425107e0b2a210cbb10c81106e2468948882b00bc5a4440f835608da202c40b10e10fd600c894100421cec4c88a7a8797330c407408b85ba1be41c2408397262d1c0458082843f087c5064083810628321e4cccb0a4e07fa1e1c32b0ec228421ddc6b70d5e14da1dcc8db14f10ede1b18696875f2bc42c080bf0a4e08ac506437f96b60dfa15ac1550c3a0ad21cecb93107229b410f8628804f250413486b50756021c2b7802686ff24fc5a3855f076d0de635c88a0818b031465b436389a2132427542fb914e0f0c1b142ab9a660aac24682c505f50dae4a0836b08c2219c04542a7891a0a9a1b5c2e71281077e22c81de86b7141447342db995a088a0eec2db056d03160ee80c486af)) (q (ReplayFast.packedGroup 6 0x1b5c01687570fd21df444b84d3106229d44a286f9010e0eac0518011002e0f6c1a583030076027442d853308ca1c22014c029013a1fec14288a70182200a014c0870756028c19384a90992094416080bd09121ca41b68235008200a412f826f007208c425c818a81232504264893d039a252419384a9005a05ac0b287590976251c1a5833115f6041c1d58a75054a021c16086c105aa216c4a287c1012211940c9825c820f24f44a081cd02ca05ac25484bb0696251c0168327013a1d5a06dc16b015a215a06cc93d034e271c4a3802d050a02740da40a989ea0e6a04ec93d00be1fa448b875d005a252451488e30a8a1eac22b840b013a251408c82d1022a096a04ec93d00be00b448b80450bc2206c18c864f07ee115c3b18405081d00b60478940802b00544a5893d013a00544a580a9005a12ec3bf8940805b0ce449e40159292245c4a089470ece00b4274810313921bd448b8941002a24f44a38767005a13a408189c907ea1b5c40d80a9097e03644a08015127a02a44a38767122e272425f802d09d2007416a857d06ce067c4a240d9846a0364017857d12890366362825102c6036a016c9470ece00544a080d9127a12a448b80a91292272436b88e3020e038c0988129097e08c4081802d053a0b542be836714722512016c94711c6206c2e9887b0ece25040038251005a000c18b4107927a001c1288107133e18340f7410783ea0dd40e783be8207073c0e684da81b70624128816309aa036a06cc339127902a649e837b07020c9c4a58947122e25040548207153225142c381c281530cac193894b122e25044a38325056e13840a189491392152200ac941129200540e681cf02050056047801503aa252449e894703e608142748339015100564a481d5128e07cc0ec893d1292041c12b816303aa1b9c3fd89470eba00544a4893d020e271c19c893c802b222c3a288a911da03642e782f7057a014c09780150e221ba44064205928e1b5c3ae80e30dce1fec0b185fd00f228ac4768665090a18042e9887b05aa0dbc37c857083e71bb448b82990a19076649e894909d2296c19c80a8820f252c52d810683ab25140ec81d5129107664a4893d128a081c054848505b2001c1288163103618340f780e314560f3c4a341d589d2041c242893d040e0b644e38456820f252c48b81d5129502a60038251129602a44c984bb020d02a64a58071066a02a40ec81f3040a1282078cad7029a03c216dc9450a7231c462e8cc3143e0b6c13f40b3927a02bc15c80b31279079612480af0ae625020abc4e90e66055c16a419d833a07943dc859e86270c4c49e43179526132a189c55f127e059c53f89408167076c05942c992921b5454385d283cb067426241b183ca06c42bd424387e6265c2f541d58ee6113a05dc0bb06c1064e44a8192827f2e4c09f4015802200544a584bb002e0ccc57b41bb8e460b2438f413f83fe04fc29f416f929222543f186d7078e04ac3e88830829f0b7414840c18c020f4c4538870817328d402f83cc812701e413e4065927a252419381d501720e8c1968341128e1b5c0498945075a0c742b5816f074625241968895064e024c4a2831d128e1b5c1a080b9075a15ac03284e90fa220c43e280c1029e252444a83e9037625020b7c12b10e60f6c1978940829f0c5c0ea813504d20f141218673087d0196193894700ca075424e83db065e250209ac621026a0d92049c341017229844a3894907461b5c19687e30df2024c274812b929222542fe85850b6605ba049c94700ca0c9c0ea849d07b60cbc4a0406592920cb444a86d711c6015c18980650a3a1c3c41888ae80cb04ac1d1832701720c4c02b894911c61b5c1a0832d112a030418b81d50492024c4a283ad063a0d0c2b580f3029212cc0018621026a1f5c0a7881b0bfa0d9446c88b304d213441ec86e100ca13c21a1c8e30dae0eb418e856b0f8a0fac259409381261aec1fc412b824a2524471832d112a04ac08e82a08627015c4a488e307460d041968895064e092405c83131036087a189c6d7112a0c4c1c34341864e0b844a0832f83960c22196c93f1382250218bc8f70bae1972189c0f306820bda181c40b0899011e1b080470d55089e4a0845f17522e4c1d480a5073e089a17aca7f12810bc629c8af083e311f40f841db8492076c4a04007800e24f2172c895131a0d32113c281044d087e1cc821f128d0af64a387e3043d0a464a488e3112a087e4a486d70eed02ce17182e103a21ae415b8071016506f663881bc83d31534548831283c300bc5ad40d7820200e4128890301ae0e6444b41bd98ba19c420d41a18bae068201fc03f127e09442a089ba8343179c1fe417f927e11a401e817e833b1ecc3da8abe82fb31746388cc3195a088c20f89770d32095417f824b096a29244c3821f06ad054e0a68a2d15ae0a4c1af800716b5051e65680a305120ec43298c5c800f09e40038942820f0c7c19940ff873a1902042cac70f021862006c00d128101f613c8943000e14dc1dd861d05221a843308613020e17a2006c08501fe09e44a1800d0bae24fc0d3866b07660a942f185e50bce021c2648949128e038436b88f30dfa054c3b1870b0e220a2c21a880906a601f4245831109760d9c00184e4810b251413c8943001a25244a386ed0dfa1d8a006c9470fc603fc04282791286) (q (ReplayFast.packedGroup 6 0xcfc3028853195a34f409f80d080e310e4425860480db17b430d4035859e0e5401a805f856e0e32020c06d00be009c49e89491036238c04b894100e22524013805f077e193c4a0893d00820522038c0af0ea60fcc10a86d70bae153c05986f10872151434088fb0826181a036c93d05c22504254830880bf0eac343868f122e19f449e830b00be1a1c34789170cfa24f4185804b06520c244a0405f870a24ac02582e303ca01b447540579292206c47188951452025c15040098bae1ad42988755114e1acc3098a070012078c10a87f503da0bec1fb88d500b211042ae85f50be608dc1d286d10dbe1c7c3f5846309f5011e3fa82fa8077251c1d3838910da1aec418401d803a006c0518046804f250449e80a3004e24fc01d89491036034a013c93d011e0c9c038808f05b225143c482dd1292251c49e86d700be238c02b803b004e206c0b2812301820b04573808d03a6154c514836d033624cc214812d129e101a038c6b900e211ea060c2d9128a2524013881b02ba170c48e408f927a028c01d8a6080bf251c02f893c8077251c060808f064e000449f8065128624f44a48757122e238c02b832710360e543f48553007605bc52387850c9e225410a80030a3a153c371871f10ee211442588fb093e0ffc14140b1800224fc49e802f01622512060c001127e01944a18917127a25243b980c1072a1fa42a98a47128e1e1418c88950bc20ab41fb40c18182251416c893d01b2124c0da40d98182251416c893d064e12a40cc896b07f503060328943129207cc4a340bb832e2d6c5e98513053502d64b0813905ae0bb405a400d801a24f2013c027127a02ec16c8ab2817725240328943127a009c000893f128e238c1938a11058e0524087811713dd02d605d80f4804f009c051893c804f009c49e80c1016a251c02b8ae7151a2984069839905ba25244128823026502d60608027127a02d446280d281af252444a83ce81a7251c02b8ae7151a29841cc814e8183009c49e893f0fee298205ac3ab127a02d40138145064e02e60e58634816b01944a185d7128a16940328943098e2a3c08c89ce804f01944a1893d128a131c0008031127e175c0138253028a169454781190209009e49e80a3004e0ccc49e894700ca250c48b8031128a02d411881fd01a6223a05ac0710981009e49e81cd000224fc0188065128a131c126801105c60c9c01383ab04cd009e4a389430bae245c0a481fd0eb6045c0138104816302744a4881b128e000449f89410ea6250c04e8031122e02c44a488e3039a13242e684090dc623f42be834881632504193809d0ea6250c0478001127e193c01d8756813b1be404e80b10f86252c000893f074625244a386d7025613a432140b1800224fc4a58185128e00bc37c809d129222544a084c9002e1dfc201877d03ae18040ab820d078d0276193894a806300c44a0403b872a0522018c9490a3e162c01881510faa1f64000893f0076252c1fb86ad128e238c367827b126e21242ed403b811e0eac01881510faa1f640588001127e0c9c1d18391029200ea048c3f712950116006877a806325044a3809d008a00c426887d90fb61f24000893f12921b5c24880b509d2024205ac7d90f920004095893e81230bf40e683270122128204ec5890a3d024602f832707f501163ea87db0746252c26d85991291010621e8a7e8063252401887d50fb60e8c22a4031806201043ed87d50b1a252c2c4858b0769010628f8940806300040328943127e00c44a282d90faa1f641938757008a250401dc32708061dfc4a484e90c02225410f4031928e01944a18045064e00c4300877f128100c60328943000224fc2c487d511ae25443a885c108662522000c001127a05e44a0402b82d6010a014c10d021617ea00ac94508fa00aa000c941005200544a3894b075624f42548001122e1d9c06184db020600c4327864d04a2021c051846b01e600ec0f68829124e25142bc831102b613440948353139607dc1bb8a1b01be12da01dc94b0ece0eac49e84a90002245c06184db020600c4079864f0c9a094404380a307ee25443b1824d046204a40fb803b0146035a01dc48f12921b644e480bd06ee146c50d851506ce2bb44a240318dae2522016c1cf12dd00064a58917128e1d9c26d800100ea1a4c36b89488003000449e82510146245c326864f123e0fdc4a8876312061d9c49e83ab005a1d9c1928949053a1f8c23581ab088e26a4562879912f100b611a8949003e0db416a4029802a252c4a488e3128d005e2548602802b02444a08ba900ca2f4c00a8b5b127a00345c982bf073e2b34005831b002e0c9c264802d005224f419380a305a6250404384c9039a12a423081a70976129c07e84d68053251440085310df2229c17785ce802f132449e800d039a252419384a908be09445c9806517a600b400a8ad7075629d4043841718ba32b43928525141a0ec42848017068e069c06c8697097608c405e877f0252123c36d4017927a32b40168a7518ba251c05184c9039a34ac4a4894518e214e437c883b045a07fc13980170ece1d743e581730662229c66186c11a7a271c665828b091a00c405a873d0a99005e49e802d128a1be4264800d039a252419389470dae1df405c87570fd2028c16982510876225c41884d3005224f400681cd04a213244a48327128e) (ReplayFast.packedGroup 6 0x14e49e894704f2250c022877b0c021f345468c5d000e24ac05183ab198625144538d3d15be099c0a68cad17a614e45ad8c7101d20cac1aa827b033e034c06c811500d60c5433880eb0aaa17140ce824b15ae0ea420b840d159a088c16d80850756028c13380530a521aac08089491a5625dc0f44085834616fc43083e703ce137c40883bd024e03dc042811b0aca139c34681ae810b09e45e9800715ae105c1d4840d159a31745ad806b062a25144a38d3d195a14e449e8155010a06f2075c115128a251c0ab8007114e09e44a1876301d614c435a898503c601640eb8861110a029c09d40eb928e09e4003894304ee1dec30087cd1a7a32b413c8bd3000e2d6c1ad8acd0446251429c8c7118ba01ac18a86711752099c49e8ac7073a19044a48d2b091a0952074c207128e09e44a180450ef618043e683ab127a13f422280a307160e5c4a2808b07262a3462e80071256330c0ab88a71a7a2b7c1338cad17a614e45ad814905160d641a884d101d6067c2c9810d01a603643b1894102da06dc13b823709b20c541ad8acd01d200a414185c90c3209b403e81bc846f251413c8943128e24f402283ab01460e2c35d808b04de25220a4c94704f2250c022877b0c021f341d5893d09fa110c22580a307161aec4a2808b151a229c56f8267029a0b2c0aa89410292134456e8237127a251c13c8943008a1dec30087cd0756028c1c584fd128a25040a68267151a022c2258443114e0b2c0aa814909a22b7435d826f129106be3428364824f251c4a288a7023e049c1a281af0da21c24387870d01f5068e13c894301b2034c3bd89470f9a330c4a288a71a7a068c14280f784f22f4c0038417075210345668947033a31745ad806b062a32b44a285390c3a104c07b81bc850b09e44a180070c221a0c30a424b928e09e44a183ab128a001c45385310d6a1af42c883e7051621841a986110f6e189c125413b87da1142074c0070a5209e44a186b503c603a409d83648507001c5ad893d158e1e0213bcb5b064508de2118557046d09be4a288a7128e2b7c13c89430dae100442e81390a5e1c220a4c27917a631740038b5b128a01ac18a8ba912861dec4a387cd1986055c4538d3d15be32b429c893d04f6164c434810d01a603643b185c104661144563873f09f20b9c2d38acd037a28341ce80e90e321d7c38a814884cf0004675425f968e144a12ec9411752182212dc72504b502f604383ab0179096e5068ae517a60c4c55242598d460f84186842a825324fc128812912b109566388c5d05b60d5c084c977021107ce34c81f2849f24f404e8327075613f417180171281042634c810883e713ac0f641bb8e720bc441d8caf005e31c2084c4ff03d903ee0dd893c8053042407d8028831f06d40c7893c808b011400684a283cb07cc0f2824e83db07cc0f6825484af1f8c2d4424b8f821eec11b86310f6e1efc237424584b224f2004c009128d08fe42a852c845308a4041423b90b624f211cc2c9128d08d6281893c844b071c122408381060812072c4c901ca252a110c27914f9027e04f893c81b70b8c06d402b85be00aa10fc2951295031e15980c6814f09e4053894a84370e8c49e421584f20c1a108c27905d6252a106c5350189081e372894a808b011449e4027927a0a1c4a54017927a0c9c0138016840b2d6c485829283e707cc17f41f5928623ac11d41f38496009c10d409f804e027a023c04712950026004894a83df01044a5405780ae252a01dc03b12950276013809c81af035c4a541ed804e08920f2c02704410766223894a83af0bec4a541d58786252a0e9c4371295070e13b894a83831d044a541b5804e1d220d5c0270941067e24a894a8337009c2de41938b1e252a0c5c4971295062601381c0830b08fc4a5417b8b76252a0bcc859129505ce11c894a82df204c4a541658706252a0b1c215129505763ad894a82b714844a5415783da252a0a8c0271469053e436894a829326ac4a541459352252a0a1c54f129504fe3b2894a827323544a54133804e100a097c0270efd04b63a7894a82470f3c4a541198aa6252a08ac8f51295043e461894a821b1db44a5410b8572252a083c8fb12950416327894a81eb1dac4a540f38ece252a06fc81b12950366486894a81a7244c4a540d193da252a060c82b129502ce326894a813f252c1678a74812f1164206839f03be02940038b92811f021c10840719296193c3b684da808f00bc35a85d70a7e31cc2988046801332b435a80090bae0b64013893d0a42106425e808f1292206c47182770b62025c11b855d046614ac0bd842f00e1023e246894880e3175c35a8041001217bc6758419097a055422c81df0abe2d6c5e9802708b60d9402c894117520d6c21884410cde2b342fb8b93168e117c1bf80bb148a0df422481fb019625dc34c825505fe092c25a8a49130e203c5748cc30a7e23f41b78c73100e1b9c2b087f505f6158c36e40098bae1ad40208bd30c8e27b432683f7172616ec4a08ba900b214ac0bd845f052e0d942fb85ed168e0dfc522894913da009c40d88e300e224f42eb84bd0d6a10640208bd31282191c22f8b9303be2ea43928a0d16b60d6c56684490a261164218837d02aa0cac3b3808f0dee0022047c02708ba191c3b38ceb1986238c40d8ba913da01045e98c73013e2a8c252880f130e)))) (q (q (ReplayFast.packedGroup 6 0x1a002c00502d225040328943127a0c9c0da801100460b64427812f0266005c4a480010c020f6c4a384e9015a009449f823503320aec1cc86d7112a04ac09a87d10a0d00164a0800500ca250c49e8327036a13240e6812f0266005c4a4860107b6251c274824d05c602b40088023109e010c11a81990002123c1cc893f011e1b5c44a85850bae038409a850680472504193813309d2251c4a2809f004600043f18053127d008e4a0893d002e02b41718a60804309740224011927a0c9c4a38011049e14f2008c065128624f4000809d113e24fa002c005064e250426480bc800b252404f8cad128e2b240088b5b000a33ac0c680bf00ca2f4c62e81df09b20c541ad8acd0a4a008400285ff12790086638800d0446287c5c9848704ba20ec0ff8273130e0cfc0c48d3d06d61a6425a81e48023093c49e89450bfe0016018893d128e1d74000893f000a0084011806512860c9c058802905b20e9c1b485d71282005c0da813309520044056894909d20b340cc85450fde1ebc3d487ad00a601ec05480b48063251c3ae8001127e01944a180b1005225041d3848108ee0b6403289430bae0c9c49e81cd002e06d42648133095204bc0a880ad129213a41668601136e06642a282af07e2085c3f786d706de023c09a4029927a0c9c000893f0062251410d87e303fa25040e684c9116e014a004c0590011007e107886a803b083c1d3893d003a0b64518839701460e844a084611256213c19283290656034c06c80d11292037c4c585b10dae046426881c1005224fc3ac80fd0622275c3f681c9003e0d4c109829f147900a6107893d05b228c43f7884f006e2a34051832b074e00a42eb893d01a2252402b898f0b6202ec36b88950a3a052c07d4029841e0c940608941005e157c5ad81ef17a60b6465689bd127a33ac06980d904d21ad435785d915ae0134546892b146211841d48417056e31740148397081a10c41a78acd158e0df40a3878101121384261806717260262033ccad0d7e12c41398987067e019a060c02f03de2f4c0ef825d1726026205dc0df041e102c4538845128a213c16c8329064a251c05d86d70eb2030205dc947127e02ea060ca2b0b2d02ee36b81428173032c3c3827e814f157c05d408d998629bc407408b931e01c2044c3b101950216661832081032e4c12e407d883e1e1c0654075901e01be6958987061e019e69e89491a5612340f9405392921be436b812a808b330c638828906ae107c084402784f22f4c18a802718b90036022800d009f251c56f827912861dec49f86a50bae252410f81a50dae062c44a85b70eea15542e3865f03620564027400d801a014c4a0400d84f2011449e800d014629844a3808d12860ac40374045808a003449e80a314c20b8c16e804b128e02344a28067114e1b9c165806f024a25042df820b033501be16e8945114e1b9c165894706de25040c7894900ea12aa033c0451282014e006893d01462984171804b07560c9c4a3808d15ce13240da8789031e24ec0cd89490d7206ac31c806f00ea033c06686010896110c36b84ab0f26019a022c94100a6251c022832b127a03cc1d587f709f9011649e804500022a32003c27917a6001c11e406b8a960ca41bc405b8fd60762022c207128a014c13c89431282251c49e80450146012c13c8943128e011449e84a90fee1d641f9822f129202044a5405380a6037c4a44053800e2d6c13c894300b6175c5a4828d128e021406180d301b22b7c4a281570ec615542e2819d0b4213645e982f3159a0c04029833b0ef61a342738089127a34f4133814d0f9a09ec268811512822ea41258ad70171016e13c8943128e021406180d901a6014c49e8045014625140ab8007114e34f456f877b04ce32b45e9853916b631c402d80df1291016e3e6894104f6330c268806b151a0eac4958c5d062a19c404580a705161b7c430884906a62a9c6a6855715ae2afc1d48417081a2b3411182830c3206f412a861d00fa34b43a1805a814f251408a8cc3127a229c0a680a70596252413c8bd3000e2b5c20b83a9081a2b345ad806b18ba0c545d48947128a229c69e8cad0a7224f40c98ac702aa0e7432081bc817332b41118947000e2d6c4a48d2b013212345a48ac7085a0952045c94705ba1bec04582570a96061c0bc89490f8e1e6a053c2791286251c06180d901a625140ab8007114e14c40f1805907ce029c2c883ed0d7a22144134085927a251c13c8943014625140ab8d3d04ce05346568bd30a72001c5ad8c7112fe042c086816f19860b743b1827718ba136418a8671010a043c06f80c11a5a0884563835b01d22b340de828904aa335c66c87c1084902164a3827912862b7c3bd8941017225144a3815704f2250c0868763114e250449e80a302160b740b286bb06e625fc1958adf0ef60364353821104ea0d8c0fc826915ba0bbc12280850e2613dc4a540b98172034c0838592817309e44a3893d12860114051810b05c20b8c0b283730656014c07585c30396138405c87590b5503ae13c8bd3128e24f40b78c5d000e2d6c4a28943021a09dc26c831512fe055c3b18cc3114e34f4133814d195a14e455380850c2a18745d4835b159a2b1c07f81bc81d32ea413c8bd3000e03fc49e4085928e09e44a18045127a028c085816506e60434195894502ae14bc11982530171) (q (ReplayFast.packedGroup 6 0x2f4c15f8947073e2b3418d871d18e6252405a8943017a05cc0978029127a000400280270ca632b45e9894318ba00b40ba801d16b62e4c15f839f159a287c6618ba904ba1c940908023020100b601889468053250449e894909520e9c05e80b505b2001c00e86b508fa213442f88651102183c1f78169127e1b5c2e9859700f209f422980331331009e051893c800b251c4a480bd0002250449e827905b2071c013824704ca02bc0b380fd044a090c10e8249129202d436b8115074e095c44b81f701c6134c074811d0066076c34a803b003a03d406b812d04720b940dc806b000a269c0df83e504e20712002c00507bd009e49e800105b202bc49f8695031605ba00ec001127a00dc4274013819e15fa003c941127a05d456380f115ae0ea4279800711ce34ac4a482d904c20eb4051814d00a22d6c4a38cad009a004c19580cd02c6049c00e80650932252a00ec17b198634f462e8bd3091a198c566820517520df40bf4013927a05d44a089490146251c05a805116b6013465680070952021c56380f115ae0ea42798b9311ce117c014860104c20eb40a68347029204bc5d48053018e004c17c802d06360df40fd807d003a250449e81750146251c656805116b6013456380f1000e014c56b83a909e609845c988e708be05345d480c705f20c6c1be83ad002600b40fd807d129202d425480290c020f5c1ea84e30622023c49f8b4703262f4c2af8161031e1b5c44a8138803b01040b9801d17a61a5c0818027062201bc030808d0432084a013c175129205cc49f8b470abe0584042806e800f250449e8949080209e45e980890052180456b83a9158e03c427980a3029a251c656815d003a1b5c66180c302b605140b28163024e001c2f280d10fde317410a841d004d00b649e8001089214245228c5d17a60e542084029928e0074656893d128205d40208bd315ae2b1c0a683a901e213cc0148b4701f22b34130831b127e00bc2af815306fa2d6c22f8347129205cc6618ba90a2211240fd807d005a04ec061402d97260584042820d1a56261c0378ccb12ee005c0b184cf0f1603cc0168a6e80e311844a04029927a2b1c014804117a6053456b8cad00e2001c0414071927a25040ba81a700822f4c22f8ad707522b1c07884f3075a028c0a680711726239c0c08acd06fa25240b98cc300a2021c11d801d00ea2ea4536807f0c5629141f1806e80eb05d449e8001128201c44a48173075a069c043823b1a7a330c24680bd1a562b1c0788ad7075213cc0208bd3172606044738acd06fa094401482d901460d1c03a8ba902fe31741ca8a2f05d2017c2a584e480eb25040e783b709c101c64a4893d1282036404481a700822f4c56b83a9158e03c427983ad0146053405e86d70212330c043823b003a050c038813702b20594093876301a21fbc62e8215083a009e0ba83a904c2009c04c814b169203e4566837d076214dc03e8074808324f44a0851f138224fc020894682eb33ac000c941127a000428f40ab927a02ac0c8416f928224f44a181c7095207d209cc4dd00dd047649e81db056d02860ba8177127a02841d5804b056e041c31a81d10401041e3ef893c82030d5c03740e9909e24f205fc93d0146059407f86fb0191027e49e8943151a00060008949013e04e44a3408f861224f2042c3c9023a0212000c949000224fc44a80cf011e11ac2eb809f017a04044a880910a32251c05f81070fc61b5c074816f0316052c104872b03d60962080c949000224fc3668101128e252404f80e9109204120c9c93f0abe2e4c5e9825f0d7d063e161844903f600420c6c73900b100260028008803f001400f401d800a0072060c0050181016e002819d00b6167a05dc0050175022e002808a80e30014038403b800a00ea020c0050082252a0b2c00502c9009e0028026831700140f74157800a055a0c4c0050589011e002804680af001402b404f800a013a06bc00501ad061e002821e830b00144a38291129505f6002817c83070014147417f800a08aa0bdc00508f2252a0bcc005055505ce002845c82df00141dc416d800a075a0b1c00503a9057600287cc82b700143984159800a1c0a0a8c00503a5053e00281c2829700140e04149800a067a0a2c005084d050e002846c827f00140ca413b800a062a09bc005026d04e600283be826b00140c24133800a05ea024c005009104be002827a825b00140bc412b800a05ca093c00502dd04960028162818700140614123800a057208cc00509b50456002815a821f00140a7410d800a18da085c0050482252a084c0051315041e0028144820b00140a14101800a04fa07fc005027103ee00285b081ef001409640f5800a048a079c0050de103ae002811881d3001428040e1800a10e2048c0050121037e002811481b3001456f40d3800a042a068c005020d033e0028104819b00144bf40cb800a03d205fc00501e502f600280de816b00144c740b3800a0362058c00501a502a600280d0813f0014107409d800a15e2047c00501650226002877a80cf06ec12a4033806624f202cc22d128d014e5c989411752117c12d404d830624f2022c6330c4224fc128817e80871dbc0314031895a10540ef4029829a2b5c182878103c22d22012ccc3128e32b42a6862a80470ebc20f401785460a9c27781ec802309cc4a340079752) (ReplayFast.packedGroup 6 0x252400d8459014a0e7c25480a30096023c5e98acd195a14e45d4826318ba198c3388019003a34f40b9848d004a094c01480bf169212b469580208053003c0038001128224f4006800302ea001400a89490036006400e802502e6123469e80a3009612a422c80a5073e023c5e98acd0a722ea41318c5d0cc619c405480b1016603ec26880df155a016c5ad85a10e4a05f46954027927e2d1c44a819704ba017400880bd026a02fc07d8138804b250449e800104a2028c02583ab09521b5c05a86b90462034c12b803301b6225c07380dc803b2504000893d014609441d586d7016a1fdc47080d3020e095c01980db112e039c06e4019801e001c0068003000a007456b83a9014a0e7c00c801b0a722ea41318c5d0cc619c44a48cad044601f45638941127a000c007800d02ea2b5c1d480a5073e0064656822313822f4c0a68ba901e2097402e8011004a1dbc522807f0c9601ba012c1750022261c19f8cad00c6005c6954023927a2b1c078401d927a00044a0801b0146252449f8b470abe2b1c23a84a90096007449e8009000a000c0ba800d001e001c29c8c5d15ae089c50f828100a620ec39c8cad00ba00445d48263075202941cf86630ce201644c3833f029a1afc3b78063030605e469e8421066d00760478bd2803724f40008a8c803324f45668bd302ce0bd200ac9410a3e24f2007c45f128100365c9800980060032003c00318e100164a28003800224f40028003109e251c1958007001e02b40ee802b0fde015c49f4007800224f40ba801500462f4c003884f064a05bc0548949128e02d41958cad05b200140b980fb1986002401c86d70a9608fc012801d127a252405e80b5000a006c00c800319ae33640aa89330f46024c04d401d804e000449e8025003a2d6c00a802309b2213c1ad8bd3159a0c6c15b852502523172013c62b00de203c0148027010100a6000893d002a2f4c011801d16b60d6c5668146804b2504000893d1292001c4a380090dae213c195832502de02a407d80bd000a0d1c00e86b50bae035c08285f10c0d00264a08001127a05d400e8b5b002a008c26c8007128e213c1ad8bd3159a0c6c192816f129202d419580a901f602ec0b98cc3056e094c05880b3000a0d1c35a8cad000634ac49f804f0326175c060800908920ad41be811703f6011c0c44015800224f4427800501560472003c001000a001c055811d01d1001e00a8949128e02f40034015927a028c4a3893d128205d44a18005068e007435a8025002632b45e9802316b614145c988e7159a060416c8527000625241d3825d06fa00544a0893d000a00742eb83470d6a14c43fa816c802b31cc00a8203024202f41578155017205cc1e5806e804b252405e893d129224fc36b8251000a00e405a8025019a02743d080d4804b25040ba8bd3004600745ad85051726239c566818104ba0df45d48005127e00ac5a48cad1a56252466183a7010e08ec69e848d004a24f400082d9072a04a402f402598ba144c0bf4023803a077a002c001127a05d4002894317a6252400e8b5b05b2251c65680b50046013c36b8025004e00a40c38b49051a001c05980b106460d6c2188acd06fa05cc0768cc3109e0adc2a580fd03e201c40a38a3100fa0e5c03783c1101d001e4a180891292001c2398401027d00a605e8948804f252405e8947004e24f44a381871692252405a82d912862f4c00e8b5b016602c408a8323025e037c289805b0c31009e4a180891292001c0868473080203fa012c93d0046069c0274023800a2f4c5c9802f04ba24f40028943128e252405a8027004600a412680bd003a001c0f180ff005a2f4c5ad8b93057e0e7c5668025195a0ec400884b1034e064a017c01d03bd00b649e8c5d02ae007c0244029928224f40188025005e00b46618023004e00745ad8b93057e25244a380b5195a00144a1800717a634ac05e88a703c60e7c56680291a7a00ec09784d1006e0c9415b84e104ba00fc1d88c5d02ae0024094403f9282330c046880f043204f419e8cd6806f24f40008175007600745ad8b9300162f4c15f8947073e2b3418d8ba91286001c0f18949017a0e9c65682d91a560e3c1c5817b18ba1fbc0458277110a14940c2825d169200da01dc001127a05d400e8b5b1726002c5e982bf128e0e7c566831b1752250c00381e3114e0e9c65682d91a560cac065838f02f6002462e8b4904ee149412e80378a2605fa014c941000a251c4a18949017a02d40148163025d00960ba8941127a00b425483a7003a00144a18007004614c44a48947016a1ad46958025127a00b40118b93128e00144a1824d006e069c01d4025807e24f40168cc3003a00144a18007004614c45ad8b9300160afc65686b517a600ec1cf8acd063600c412e837d004a18ac20f8a6f076204c462e804503420d9201fc06f006e0aa426789990222044c2f28583017a00a4453812f0c1e002428a832b0b8627cc02a806900ee00fa018c947000a00c44a1403b803a2d6c15f800517a624fc5a3825f0abe077c053848303022b341be801d000a250c0038531127e175c35a8755198632b44a38949004a18ac08d811f0a1e1c8427688ad0d4601ea01bc175129202d4003801d00de02f401481e301fe04ba017c48d129100b64a38005128605cc4a44023804e251c16c810f003a2d6c5c9800b000a))) (q (ReplayFast.packedGroup 5 0x2f4c0ef800d004e3174003402180422522001c00300b9005e00b894880ab05d403740018002017c49e400d801a0972005c00d0015014e001800d08cd01460018300800f001c41d404f801a08a44a04015802a251c0b98948809b05d43c5400592920544002404b801a0afa024c007143d011e2678940805700ac0248014808b00ac0978014808725043fb893c808323844a0403f9382250201ec17512ed00ee0ba89868073053449e4037928212a449e40358a720012018c93d01d62522017c141128100960438940804703344a3401f817a252200ec25112790066051893c801f00340078949128224f44a38015000a000c0b984a9091a2ea4131875317a6025c5668301003a34ac0ab8019012209344cc8d3d00462d240128941127a0064085801e804b12b40124023928224f44a38015000a055c00c809102161fd400f802e803300340078941127a000c4a38949002a05cc254848d1752098c3a98bd3012e2b34180801d1a560064011893d00022a32011c013005d006649f8b49003200f401989991a7a12b40124019928e006449e80a300450096006800302ea2ea4392817c804725244a380f3003a008c22180d2804700544a38949127a00ac4a080f3065600740b980e50952057c011893d067224fa011c231012a272a00fc93d0002251c4a48941024e00d44e48aac803b25244a38941002a24f4000801d0146049c01a801f13922ab200ec00d000a250449e8175002a251c4a48003000e00c45a4802515ae0074011893f063e14e462e875317a611640528261062a19c40b982db095206b4656806f08ea088c1354025929225044a38031127e0c7c0124031802600be49e8941000e251c4a4802b001a0054002800302ea31743a98bd308b2029456380f111ce2b3450f8123017e14e413083150ce21b5c6958173017a1234082812f04ba06a4033402d800a251c0ab8005127a00ac4a38949002a04942eb801b004e053c0458885046614bc2d284910192028c0b287eb0232038433f80f68057252405a89468053000449e802b1281004e0028015128e062c0ab801b002a004c014402b814229fa014c5d7026500860038005000605d455180c5031e261c02180168027005400286b50a62004c3fa80210465009e000893d135a027a010c005002a229c2eb85c100da04aa00ec00f128224f400683a9014a0a044738acd05f22f4c18987530c5e1cd200dc9470033003c003893d000225040068003002a00140ba84a9003614e45d4826318ba252422c80a5073e198c33886d7016a02a4051804b195a023c5e98acd044601f4013800f000e00044a08005002a24f400681750006) (q (ReplayFast.packedGroup 3 0x3174024803500162d2457a8053003a006401c8d2b158e013c0038739031a00f400a8cc3010a00941d5803b00aa003465680170066000c0108073199600240268a6d03650026004850a801b08ec4a0400b801e00b2002c00f005a24fa000c001002624fa000c01f005200d40068001195a07fa000cd2b001a00d40078b5b0016012c1cf803f17a62b34028818d007a1ce400d80110076015400b8041008e00940218001049a05ac01880b701de05c40178a6f009a332c6618023000a00aa018c0db127900061d58025006e23e4000802300621e840224029801e2d6c025839f007e2f4c5668049004e3172006c029001e) (ReplayFast.packedGroup 0 0x13800f16b6012c0008ad711ce001401f8bd3159a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000004080001000000004000810089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000004080001000000004000810089000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000004080001000000004000810089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 100, 107, 122, 156, 175, 182, 205, 231, 234] 0x48000002000004080001000000004000810089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
