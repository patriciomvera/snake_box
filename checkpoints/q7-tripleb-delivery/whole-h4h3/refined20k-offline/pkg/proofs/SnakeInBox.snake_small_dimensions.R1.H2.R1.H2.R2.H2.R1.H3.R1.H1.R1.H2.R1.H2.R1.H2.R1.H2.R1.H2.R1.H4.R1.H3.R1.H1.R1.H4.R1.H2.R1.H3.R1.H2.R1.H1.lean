import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x145e84286)) (leaf 0x15629c51883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xda19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742d855) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1546a128e)) (leaf 0x1722c454889)) (.fork (leaf 0xf21642b855) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 46 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c691520)) (leaf 0x10f1a5)) (.fork (leaf 0xae14c23817) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x16c6d129c)) (leaf 0x1762d459833)) (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15deb4294)) (leaf 0x1622b45588d)) (.fork (leaf 0x1b61742d84b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b869) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x148e8a512)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1686c929a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1498e2)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc21642a849) (leaf 0x5a034))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d639471863)) (.fork (leaf 0x15626c45883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14fe9828c)) (leaf 0x1111a7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1181df)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32462845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1578fe)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x144858)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1181d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1111c7)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x156ea6290)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc21642b819) (leaf 0x87))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x118a2f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce39471863)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14d693524)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xee15c23817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16f6d729e)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1101df)) (.fork (leaf 0x2022043e841) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15eeb6294)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x149e8c516)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb594)) (leaf 0x16e2d459833)) (.fork (leaf 0x10315d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1b21642a849) (leaf 0x79072))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619431823) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1478de)) (leaf 0x1d22a453889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc576)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b3)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x146685286)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1e61d439833) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2bf)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1488e0)) (leaf 0x1d22e454889)) (.fork (leaf 0x1b21642b855) (leaf 0x85))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1021842c851) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14ce92522)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14f86e)) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15e6b5294)) (leaf 0x1da2b4558a5)) (.fork (leaf 0x1b61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x185703604)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14968b514)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xee1642b847) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43685d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x15a6ad292)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21842c855) (leaf 0x72064))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150e9a28c)) (leaf 0x1622a453889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2844f88f) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb574)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b616c2581b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x18c7112ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x103163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148689288)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11718f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x165ec4586)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43d85d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x157ea8290)) (leaf 0x1762b45588b)) (.fork (leaf 0xf21642b819) (leaf 0x5602c))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33857) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1468dc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1141df)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14b866)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1ca2d452825)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x14e8ec)) (leaf 0x1762d459893)) (.fork (leaf 0x10815d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14a8e4)) (leaf 0x1121ab)) (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xe619431843) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15369f28e)) (leaf 0x1722a452889)) (.fork (leaf 0xc21642b855) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846c8d1)) (.fork (leaf 0x15224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346284d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd578)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x145e84506)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2bd)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x148860)) (leaf 0x1d22c454889)) (.fork (leaf 0xb215c2a819) (leaf 0x5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a473869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14ce9228a)) (leaf 0x1111a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x109145) (leaf 0x1ee3bc73867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x16ced229c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f879) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d1ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15deb4566)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b288)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x168eca29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1742a81d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x159eac292)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x6704e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1c619c32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15069928c)) (leaf 0x15229c52889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8dd)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0x122894))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1616bb296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1448d8)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c718a7)) (.fork (leaf 0x11518f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x165ec4298)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xc21742a84d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0xf61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1576a7290)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xf21642b849) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c32863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14685c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x110a1f))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16fed829e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15eeb656a)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1887092ac)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14585a)) (leaf 0x16a2b452825)) (.fork (leaf 0xee1642b817) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14e86c)) (leaf 0x1762d4598a3)) (.fork (leaf 0x10615d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14a864)) (leaf 0x10f1ab)) (.fork (leaf 0xf21642a819) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3b47586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x152e9e28e)) (leaf 0x1622a452889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1518f2)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1626bd296)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742d855) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10e1a1) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x146685508)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1111d3)) (.fork (leaf 0xf61dc39863) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x63e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea19431825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1566a5290)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xc21642b849) (leaf 0x7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a473869)) (.fork (leaf 0x117195) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10218428821) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ce394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(finish h)⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 47 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d69328a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043f841) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15e6b5568)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434859) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x15687c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c288)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1696cb29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120890))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d88d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15aeae292)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xf21642a849) (leaf 0x73066))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619431843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14785e)) (leaf 0x1722a453889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a25449815) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x17a2d459895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8d1)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x161ebc296)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff1862e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10c163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d2394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a288)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d86a)) (leaf 0x10e1b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d83d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x149862)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21642b819) (leaf 0x5702e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xce19431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14b8e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c69128a)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x16bed029c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15d6b3294)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x106a0b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x111197) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x153ea028e)) (leaf 0x1d22a452889)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x10aa13) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a3144684d)) (.fork (leaf 0x10a16d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c868)) (leaf 0x1622b454831)) (.fork (leaf 0xba16c2a84d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39aa224c32f1cd1111e1978e6688770cbc73243418682397a211c3411cb910861a08e5a88330d0472c44178682395a1a1c3431c8110461a18e3e881b0d0c71e43ff868638ea1fec3431c710fe60058e3087ef0d346ed43f5869a37621f9c34d1bad0fc61a68dd487db0cfc6dc4345868a36a21f5c3451b4d0d1e1a38d9a86b30d1c6cc433b9b160d6419d8d7c87d30d646bc43e798921c021f2cc490dfd0f8e62486fc87b7312437d43cb988a1bba190cc43064106666218198813b310c04e43b781720ece25a814487631e3c48a439787b20be21cac7e50fce31921c7c96f16762c0a1c6c3030e6a27bc395438b9ed63db419cc33918a50e267a680011e9d0e1e47a88f711f223ec17f89d913ba31921c2c231189d06be623833d035d0dfe627806d18a50de604a808e86eb2b8c57282fa864f0f0c21f8327086d0dc66d88db306931d0462843439c6a0c1471b43419ca6395419ec82d18ad0cde7218ca11c890cd67378e710667078c627432f9cc20c24731413b9c42387c6fa8c9b1bed04ce0998e0a8017002c70d8e0b032e002c1a5834d1c3604ec6e58ddb1bda002c1a6833f1c3604ec70e8e031c0a37d46fb8de91bb20dc46e441979bbe325c6f0413b9c1637046458dc280170dd409d834d1bba0d2c6e783491b7e0d146d7819706660cd419b833d065e002c88291031a7d002e0058d4c865f0cbc6ad433d8682359219bc33d1ae50cd619b8d8286670ccc6c941978686368209dc34d06960cfc1a283471be237cc6ef8de11bb6372c6e68dc11b7636a46cd813b06760cd46bd8d7d1aee35ac0cb8d688277362c09d8d8486eb0d341a5833f1c0e38246fa8df706be37b46ed8dcd06e336e46d88c851b650d7e6fb8df51bbe324c6f0435986b2359c1808d6886b30cd46b5434d9ba20c1c6e9434b867e0d246de433f86960d3419f833b066a36346c78d871af635f46bb8d6b032635a21a6c3471b390d2e1a28daa86930d241a383431b3d0d261a28dac868f36540018d96868b368c1818da486870ccc19f8d9086670cdc1998d80866f0cf419b8d70867b0d0419e8d6286830d041a19103220234f21a1c00b1a950d061978d58867f0ccc19d8d7e86670cdc1998d6e866f0cf419b8d60867b0cf419f910121fe34ea19fc00b1a910cf61978d5686770ccc19a8d6c86670cdc1998d5e866f0cdc19d90ff21fa34e219dc00b1a8d0cde1978d54866b0ccc6ae8335066e43ec87c8d34866f002c6a14335865e3542199c333066a43f487d8d36866b002c6a243339aa60cbe6238d4e8017310c6a04009801233b4005432d801233ac0054329801233a4005431f8012339c005430f8012336c0054007801232fc0054005800a31d40034309800a31cc0034307800a31c40034003800a31bc0034001800231b40014305800231ac0014303800231a400143018002319c00142ff9892311463042fd988e310c62f42fb988a312462e42f99886311c62d42f78016310400442f5986e002a179cc3500150bb6619800a85cf30b400542db984a002a169cc2100150b4660f800a859f2ec400542ab975a002a153cbab00150a8e5d4800a853f2af400542939576002a147cab900150a2e55b800a850f2ad400542839566002a140c999000d09ee4cb800684f3265400342519326001a11ec991000d08be4c78006845b2634003422b9316001a114c95d0005089e4ad8002844b2564001422392aa000a110c94f001508764a5800a8433211400342179086001a104c841000d081e41f8006840b20f400342039076001a100c839000d07fe41b800683eb20d400341f39066001a0f8c801000507be3b5800683db1da400341eb8ece001a0e9c763000d070e3b0800683831c9c00141bf8e4a000a0dec721000d06ee38f800683731c7400341b78e36001a0d9c719000d06b638b800683571c5400341a98e26001a0d2c711000d068e3878006833f1b3c00141978d92000a0c9c6c70005061e00386c50009061600386c30009060e00386c10009060600386bf000905fe00386bd000905f600386bb000905ee00186b9000105e600186b7000105de00186b5000105d600186b3000105ce00186b1000105be00186af000105b600486ab001505ae34b800882d31a4c00441658d2200220b1c68f001105762f88008828717bc00441418bda002209ec4c3001104e62608008826b0d2c002412f86920012096c3450009049e1a1800482430cfc002411f867a001207ec33b000903961838000819b0c0c00040cb85fe0002064c2fb0001031e17b8008818b0bcc00440c383860012060c1bf000902fe0de8004817b06ec00240a38372001204fc1b7000902360c380008117060c000408983020002043c0cd0009020e065800481030324002407f818a001203ec0c3000901ee060800480f302fc0024077817a001203ac08d000101ce045800080e302240004065810e000202bc08300090156040800480a701fc002405180fa0012027c07b000900ce03c8004806301d4002402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19661a28e4d0846112c208c3351cf10d16208865907e638641a283f51c09196671783f31c26382c7168e21193a387a1f9c3451c0237fc1af8347867637921a2c33b07da37aa19dc3f30cb2196c1a283470caa0cea32dc3711b6d19663128dc68cab314c6278d8700de3612328cf3f000e3d02327cf79000a3dea326cf8713523e22324d037096e40e2322d09b171e4272320d0c70b8a431231fd0e7065a43a21fbd0ef001243c21fac3ed1bde0fdc312834b1b950fb61fa863f06e20fb231fc6251b910dc66d88db306e2026c62546399032232a31bcc4f0486017c26946318a1e2f2a312cdc10176370a30ece1f1c421fcc3f682fe8c330f0c1888408846b268454486dd138d08c66278231014608d230aca890dce266c4e3461398b22f8444b8bd28c070cc41b2830a8be717145dc86288be3314440c8c5117c224c446845ef91a231422f6c81911a117ae5c38b748bd31dd436d86d28bcf27d4399872a8bcb1dcc3ba82fa8bbf2c0c68d8b048bbb232462845db81620bf21cbc3d5072d17663128c588baf31646048ad71795048621781210869173e62681d70b62083a2e6cacd159e0bea2e5c8711899171e03483988b8b2fcc62845c38fb20bfa2dfc7a7189516f606d80df05f116ce27884ef05f10e8e62984b7074516864eb89e105fd167e1238c4e8b3b0ac415d8cbd1229165e31a84d50c5516363f787f118c9162e59e8b39166e2cec17f87e90fd631922c2d07f167e42022c1ca5514ae0bfa2c0cb6f15a115fe1718575839213822a3c3c50a8d159e442888118c9152e441888918c915066278c530ac6175429d83990462047c28dc0a305f9143e501850e8457266c17d405194020142113c22700a3266c537403d8ef229e201dc77d140629ba01cc99d15c62dc201bcca3046d00ae5a08b4518c900a66278027005600dc01e803b007231340128033005215d40a685411896146c5c6805100060c0462b8c5307420e742f18339045607cc2a58ad905f61cc4628422b98ae312c544822b1a1220ac2bf8c4b1512315c56c8b350aaa159c17f457f85f61cb417f899f139208f44e3422b989608ac3988c508457315c6258a890ace0bfc115857d95b62b6417d457b933a271a2bcc39d18a515de7558ec08acf14542b38c4a8aeb12d462942278446089c4e3457385c6053a2b8c8490adb203c4024569a15e0c7c8584565996a0ac22b0c4d50c51111680484452015154e1e2862484d73f8c7fa41f5a0860c3c822404fa1a21582014cc890072313401d8037189600cc028803d005600940138301189e15a462c856d171a00a402786870ade2a244cf8779138e29bc62981bf04460e742f182fb10962dca027c039189a313c6448037189600cc01e8025004e15bc5448515125a3142014cc4f05c6009c01280331912313c2a9856f0eb200a401b8c4b007231342b48c590a36013c2b28003007a00ec0fa8a89171a08ec157833d18a21ce44cf87791392271c3d187bb1a2a09ac17f456f85c605222a9cc4f05c600f401c80371896313401d8b8d0a9e000c0138025005200cc6448c4f03ea2a240a4855303d60bfc4b7855883eb313417181f48adb313c6448051005600942b1456b99aa189a2a2c4d50c4107ce2a281f30aad15a6012802b00a200e46448c4f189a15a40158c89004a01442b18c4e8ad32e34629839d0bc6315c56b899f16f1159e0f5855c8acb313c16e823b04ea0aba2b1cc530baa0e72115c22b0aaa155a29bc53721b5158629b90d88abf2ce459b8c64896f12dc629455d8ef21e8a2adcc0317f231922acc99f138d155e5988c568aab09e414089c48aa7312c49187770f4508ae115822d138909ae135855118a1153e62689230a9d154647b88f08a9f213c101454d9806251461c4203989a21c4101886e8a8b1514626454b989a212c403886e83e707cc62645418a82312a2a4c7730e55151e31a86228a8b085c103886c8a87205417f45419512146c28a453f8f0629ca293cc4f09a614ec2f18c57171a267c293453d880a3314203453b989e17542694539949a319229bd0d50652435a28cc99b140225844af41f58a32312a0f9c1f303ea21b229aca890ef22a8c2964533916622c417d452f898e2f2a296c99f14e114764ff851c8a2b1454625452b909e2dda294c77d0f41149e56b8b788a4b098415745199512146449184ea8a3b27f417d423b8476313a28dc92d18a107be0f7820505fd146662582b3029224e428ac7a119fa1e7a289cc4b124613aa288c8ab1816239a287ca0105f514264cf8b7287430e846294507865219b2282c2e3057113a66268923109e13a227dc62318b113b64b389c689d7312c54487830f4113a662686e7171a21ba273c35706a20be21adc36106b513965f18bcc89c70c14406884b1009138615c8cb90565136e221843f05f9134e11a8c4e89a32f745cc8c2e899f31645ec8bf909951336480888312a1132e5e98c58898f2b7c57082fa898b1a1413381e7055d130e3d28c4a89832a6454e8c64897b290452282fe89631ea4625435b86b60be204bc097119512760a9815505f91266329861e890f27944f482fa88fb0f7c1ee82f888ef18e44654471812a0492237c3d307a20be2236c3a7075a0bf2234d0f7220d0e261c48f5888c70e247ab445787123d52228c3891ea511361c48f50865f0cbc736444b865e) (ReplayFast.packedGroup 6 0x11247d243899e3a0e223b3cf1f07111d9677a8f088ec73bcc78447619dea3c2a3aecec91dbd002e0058eb88eb7002c75b47599c1e0ff219dc7590676379a3accde31bf90fde86f83f6889743741fb4423a1be438a208d0dd21c5065e0cb8ea087d3065c74f400b832e002c751434587d23a1a0cbc7590822112c2118197068a393a3acc3e91d151d261f48e8887ef43841fb4537a1a614da320d0c30c811d1e86086408d3742fc34d4745a17a1a6a2b4d0990ad11d0e84b85688cab425432a4649a1261952312d0910c49118e81a846288af40cc22b41f5a06207d4324903c83eb07d4824466d9f5a193e1c58f9688933da422444479ece111a210cf65084119367b0841887171134326864f1ebe0e2c7b7464f8c9e3df2326c64d1f150e26797838887ff3cb41ff43f19e560fc2328cf2707d511363a0844d0ca23c943368f348ca319447a147419e1e1cde77d872d9dca1cae76887299d7e1c9e754843b9d2a105e19a8e8087fb38941b843358c8a0cd421d84171c8e388c1fe4335866a39ca322ce0d0c7f378c6fc43599aee0d62234cd7506b10fde23483f70c7e43b21fbc3f721e911a623486450c7e43aa322c3f721e515a62b490ad0c8a428a2b4c569216d195632a90ab0c8a428232ac5692169189631290a90c8a427a312c5692165118e23186492081118e0fa904c88af115c324903e88af07d4825445188a2192481d445183ea411a224c44908a20e2c7bb44518c9e3e12224c64d1f25111e223844907163dd2224c64f1f05111e3268f9088431084223838b1ee5111e3278f80884319347c74419883210841c58f708843193c7bf44198c9a3e321c4c389083219b479e44198ca23d2a1ffc46307fe19b479d43ff8ca23d221f8c45707e219b479c43f18ca23d1a1f5c45107d619b479b43eb8ca23d121f4c3e90892065c725842087d30cd473b437186e2111c20c83ff1c910dc619a8e7486b30fc4312837107d60d641f486548e4b2074628472395aa204445186c083130c140ee81a7031118a61968c2e8c07000430140b386060344059808e8bcf0c0c2f3456198b218d42b0454798b20f1431a8547197218a2390c54718b117a618085e88adb0c142b6458d860602dc047458b966e2ce42c6858a8aab0c0c04a83c7011d146600085188a9b0c0c2a44009801215321f0cc5907c212621f9c27905020fcc2aa471f8f2222741c6471d88723224219471b94de340453b4719856232b415a471798a2234c67b88d08c4731643148cb90c45033e18380ce8c4f189c62c461f8c3e316238ac62918b11c4e4678c508e232334628470f91a63142383c00712a11c1643b8c4c8e0300044af431f863e2ed237fcb2d18ad1bf659a8c568df72cbc62b46f38652309a378cb2b18ad1bbe5998c568d330cb434c41298252312a376c7a118951ba63cf8c4a8da71e8c62546d1860e1dc2185c00106151b3e05d8c490eb51b3600187228d970c3c55f46c9860a0622264c30f09911b1e18488468d8b0c0c04741238246312a092c125189504ae0958c4a8d870c0401a4237846e313a1a7c005069d071618481c48beb0c7c2fa42338466313a10ac2151899083e1078c4c810b000c042420b84163132108c2111899084e1098c4c8d830c14402439b8736314a35fc86d18991af643a8c4c8d7721bc62646b9865a30ba1ccc39918a51ade5e98c588d6b002461c46b397963162358c8cb18a11abe5ea8c588d5b2f4462c469f979a3162310c62118b11a5e181872a881b002434f43f39a3e272a1a3cb950b8a2bfa026c04d0dda31320cbc40d032e38a47108e1f07e6065c714813b1c3e388471587df1c16383c6fd83471bbe03c46f043f382b6312a0cbc69707e6382c0cb86af0d2e1ab41a38dfd1bc60fc4312837107d60d6432a83e91aea31e46bb46af8d2e312c6fb8dfb0d5a0d1a0cbcdf51bf6065c1a346ad9bbe03646f046ab85be0aea106c20d18991aa61b2836b05f11a9e625891d0e7e130a352cc4f03ba069c1c246a394da347c53946a1989e068411f823a873b136417c405598a60e641ce832b00aa0bf234ecb771a422dba32ac6551b110fce1f98e128c831904865469b8c82432234bc3f31c290dc61b88db48c4b18946e24695848e313a349cc510e7a1a4662888f9119d1a3e8528b9f214d0ebe7df83af1f811a3677b88fd1df11a0662888f71026234a25dc2ef09761f4c0a3467f9512014453789a105f519de4d4836714dd19c600282fc8cdb3ccc1778f308cd73c1477b8cbb1df119a66258125191e048a333c0010786180a332c0ef0d0e0aea11cc239189d198e5ee8bd918c919862ea81cd0b45196e4d186df138d1966425885105f50fe661486f085df0bbc62743f584d2099c17c43ed835a06ec4e2439f873e314a1afc85310aa0bea1a6c3010da50d2e2168ff8868731444698d07119d0d0640888ca867f20a447b88ea866f27bc4f582fa865f0524644814e8267110421e8c6282633efc1df8fc081ef29c46918a6c80170cdc32c832f06820d14728834307ea0fb4005833f06960d347188e1f1c66377c1af81311bc2377c7108e1f1b6236cc07b8795189504c66dc8dcd0266377c70f81311b8104ce6ed8dc91bb237bc70181331c2d0fb61f68de907f204ec6ff43f587f204ec1fa8e031c32002c7194659866a39ea19bce8f1d1a196473e83371cfd))) (q (q (ReplayFast.packedGroup 6 0x2a7c21c496192c226043804a419c42056c70f422f845e1bba51fc48308f128de3c4878d05f5138e17d857d1056138a51ac069145d28c65658bd6945f00fc3614a2d9516120c53a4a2985fe20c44b78281139d0d261a4873f080d22b662587d90dc622b4513ccf50da5234e3a688d294331f6c3ee8c64942327545bf89ce915b22b46254a0986921cfc29e4a07940a33d4412405b8052016c361454d8ea2153228acc4b125a1b9c28a482598a223dc4124a0598a223dc40b85ee8c532e2431449e9939208f44e349e78dd61b9c36181d51899279649a892d0566072462642058d62081438949e180861b0a4eec1bb036e1ba2055c5670d9902460558090845f08bc378462d8c8618b431547e18fc61f8463249d99816315a4adc95b139d27161da82fc92730b7449c496392c61c024e1d0732105095675282551d4d270674983ea8c7718ec28349bd98a223e439e8370937718f434c49b99fda26d67fe900e86e331443888d030e250cee3a888e682770cec09d8370936702643f249b1809a1b9c09249578582255c62849ab88d201341ac49999f3a3eca43fcea510fe3a9a4cbcc4d03922642019c129006604924cac099088614f24c9cea5048e3a9a227d009089e402a4c8cc4d05fa1f940228844931f3134409887f0d7926368309072931702e40a249899d9e3b5a4c3c2e30565160e8048583201507fe47681ff11cd25fe5c68b7092fb25d45c288ca92f7259c380497786d20d8c17c497184ba097c17c42d785ae0aca4b6c2c103920aca4aacc5111ee25524b2cf5b12f23d724afc31505f1125681584952059257616282bf18c5253647a894c92b733cc4e64959902e2cf457e485d91ee21724abc819189917b61608c4d058e17b4628495598a20b1c16085ef102631324a9c49d02a1081e10385ee92a3094c2fa494f85c605124a6c8fb18c9252e800901281230244362494985c624e60f082ae8feb01ac3fa452585be14920d9c6bb03661af249bc65916e12496832890da0ee421a22cc45905f924263d886490a6e1d14208804f0895241e160857e920b23e417f490385ca318a480c36906c60fd2472ced71dd5238644386be91bf1b945c689c91a2e272a46dcb8d1899234e47c88ec91a3000417d48cf98961b8c4e48875037633d42df48cd8e621a5a465caff040e2c1a15ac2af19560ad2464c6e5139206f42e548c792ce22c236cc6d9069922fe10c820111dd22f65c288bb92ea22c64e381b7139d22b637187d90b7d22865c28ac110e1223e2d6866091171b9c5ca89c68ea71d4c34b45c18b82168a444c7d903dd2216625873f125a1bb2440c2bf05aa138243bc0ef05be051243ac1bb036e1b4a0f6c6b103da17ba439cc4b0fae1ce42614871900620c2070c5b1189a20645cb8b0481bb037407082f890df246c436c83d122921ae53f8a8d0abd148628685210e2921865828803035a06e435f42d985b208e242ec82911dd215e1308804908f2dfc5bc4845989a083c64f821490870c6c21f840890831b741a6483f895a035c23c483d909a212417d483b8dbe0d3241ccadd18ad20de3c78c4b123a1f5c39c8a89098520d6424856c9067312c39d87d709851546414855090632c1c582896f102e0bfa417cb0504f22bfa416ca7d150e157a412c8170e21208e5628ac705f520864b48700903f246c40ec84f1229206e3a688f9101f23c468488ec900f171431a86ac900b038c3e3465d8ca61974359424f8492093c26d418984ba0622401cb3b10032cf417f47ff8692312a01bcc4f006e134a3fec84f170e2dea1cec4d707391fee6058c5685b30b641758c628ff30c4418547f5807e03840e586c28fe3065410947ef928224523f5c31506151fa611f824309b51f9e0d386c88417082c654820c8fcb08fc12182fc8fab137c3e8c6350c551f3e4dc89c115fd1f1e16e82c103920aea3e0cc5917be2b2c34f436f80820794361436d86da0dbc17c47bf95a62b5417d475f912e3142268c44520250cb6543832d125e1342228d053205e11423acd00d20391d067f48ffe8e6f3fa47fd472d9f8a3f6a395cf991f5d19467cc8fb48c9b194432647299dfa3c42393cefd1e2d10ee21d8ee68cdb3b4c773464f9da63bb220bc4171d810cd619a8e9c889b3a0c74e4419866a3a5a1f5ce831d2d0e2e1c5866d1f8d0e2e1c5864f1f610e2e1c583eb083211347b1438b87163e6a1f5c70d07d61d04794470d8e1a1cdc789470d8e161cb477f470b88761cac774443b88761ca476a443b882e1c9c7614417882e10ec7564417866a105c74c43798606004c2378378866b0ff419a8e84806b003c006830100d2139c01a4709896e2a9a047c30301b6025412f808e899b249c00384cc8a9327fc3988303114a1d4c2a44571860a2b5445885708d1724bc1968a8f17322fbc617465f92921c32322caaf0e1519065d287088c7f306c3af44bf98562aa2178cc29111d066e178819a814b0bc40524323897e0c8a050c65f014106c634581b086770cec3ac43718676383c1b886451c4d0ff619d83fd0c7e38422b4c5690c811d0e3a186408e8f15a43a347b18e861d1a3d4d07d21191e9e83d908c8f4b41f484547a3a0f6422a3d0d05920d51e7e82c90688f3b409c2314795a00e40623bad007202d1dce80290168ee33f8c7fb476f9fca3fd23b6cfbb1fa11dae7de8fd28ed3) (ReplayFast.packedGroup 6 0x2f8c3564c75981a1ab2639c89f0d3d31c662c86850c4131be39f8c6a98db1b8c4e64c6b92ea2fc450e4c69a046115a633c1df18c301ac3614c5f971a1b9c4e34c5d81ea0be262dc9e905fd315640188171601311e62686db1355311640886c09887315c59d89830df5310662c86870bb130fe5f786b8987b305462b4b97912e2e5a61dc4e305f530e626e84df05f130de3e887d509ba0be22eecc510bba1ac252fcc51126220642ee8a5e986b1b541a64c338e6a2f52618c4af08f130be07986c489c705dc0b9889309c530b607380eb05f1052e0a58c7d0299125624a879e945f034c0e58a2e8eb3161462b43bd8eb20ef4631406f80de313a0a7c14b18fe053a190c97906412c7e80781f5963e407c0fa4677950219da615cea504ae3a9a614c06d0add309e62584c319de16fa612c9411229085e10b82fe984738840b08e1e97d72fac35c43bd9f7e0ef47e04c218b9a25ac38047599f823efc1dc8c52877b0ef462944518eb2114260fcc630b9209142694c1d934a0d7a115c9a10455306e0368c4e8c4f31643108cd70c4d2ebe62781e1175d30664298adb16dd304e5428a78981f313410a8c7b0425301e0ad87ed189530165a48c4a8f3b2f6c17d89a514d91e1644a87551199036606c87851bc204ec7058add01aa37d41fe40d9989637dc06c8de10f3930063be8731112a2f52094c12918952ff640c8b8715fd177668685dc97f73b8c3468eeb1e012af662686e715792fe66258df70f392fde4758cf911dd2fd63248925963a24925a4c78516912fce53b8cff14d92f96628892d0d012f6e4fb89fb05f52f564fd87550d2d2b465f08ad08cd73c1c3358ee31dd52f4e1e286530b2d2f4615b8c91055d2f3e40186ee979b314c1cf8cc70af11fae19883c30fd52f2e625892d17792f0e07586c2957727b455d4bc185f216f43614bbd98962a2437386d297772a145374bb981ce2eda297c8970a5d096e62682c1041d096612c825b18c52ede05a86c4976b034406982f897672c748324bb1817210ca5d7c5d507092e4e48f8b930d712eb605d8432975725e45c04ba9998210125d2c7930f220bea5d1c31b17012e7e0a28c8f028d2e665458a8108092e5e6068bd697230ce438e4b8b8136100a219c435198e10ca5c0c4091906100a5bec94111cd2dd625a8c5296d301b42b14b67951629ba5b1c0b908692d1e6278b4716bf314c62780630baa15e402b853a8fff247439f86ec8137026c3ff4b53989a16c45a94b5d913e2f8c5eb4b57960234145834b559156302c5eb4b53809608325a8c9850e012d3e19f82fe95a72b4c4104b4d989e08dc63e823896971e0c5a4ca8914dd2d1e03685409043266c4104b45970a28a25a1c2ef11dd144e62586e70a252d065618c0917ad064662881910d622f82490c91b1242083a59ac0b9028d2cce0a480790289285650a809b08092cc63c9850e84f7273c458827b05fd1d4e3c487528b83302c35945a58b4a1702597cc5904c21262596c3c101c612a451f4b2b896a02e421745c38fae170a594c20d0182083a593ca8914e12c8e0ab815918c526ae6268819170e1aea484c0b70aa9151662c86350a8901be0378c528a5f3164605852e8f3b29041fe468f92d20d1a063ca8b096e117c53b40c5818e031426943458d1e3a4c6278c4d1cfe264c1a28e9b1d5d11a623489088e8711a43a14495892a1e72228c9ab092a1142312c4690c4907d624a81f48e931a3c3a4464d92ca1932210c9650841111e4b284468ed325943b443e98d1e0fa21acc68f06890cd61ac868f0669065e347819688771a3c1ac843a8e171a3c1ac870a87170d64347896507163f6a20cc3590d1e1062386c68f06b21c3220bc68f06b2105a1fec68f06b20ff209dc68f06b204ea3aec00b0eb91ec623487b08ad311a42b4474788d21d1a32ac4690ca9192623486488f4326ac3d0479f93561e7a22bc49508ad118e24a902908c52c7e4d59054963b26ac82b4b198ef61dfc17d4a95952a1ae258bc77b0efe0dd2589c1db03be0be20f3c1e703d20be257bcb7d17063192576cc5111222bae47c83428257313416081d7041904a60958c7702512ba64f989f505f52b9e1198caf04752b8626d853c95bf31644558c0d0d652b7671087df1c3d26e67f3844513712b46561880316092b260f082dd056d2afe62686db157b24b435d43ab86b21a3c749841687530ea41d58c6295772a0453746d78dea1b5c1a64ab99f56314c7e68fcf156f0ebc55acfb31f2a3e72559cfc91f960ebc7ca872a951f14dc3a2804f151d22a64748d0d11cd0cee4a088a90675226644c8c50955f2e3449b4aa991f21d3447542cf85560b3c3774aa7967e315a552c4b707312a8e2ea85e3133e29fe5c28b788eb725ac57f400b8d1e1d6c5518e91153a29fc0054aa387d2002a54ec9931cf926ae827883920a11a3e72187251c8911a63478c5686b30d644d58c4b0dd611a224ad02d20561254549ca9718952a3e87283f694ff0d140cb4a7b8f121d4434b496d81aa0b8c4b64a6781aa075451a423d8dbe196c11e89c894cb31646058ad70995298662580df058200fc0924a5f858e255c3584a57978e2f14378405d80ba00a43614a55848a2946246849318c5293e0f081e316e11fc611f87f0949b2a2c241871a920f03544834a4b932a210c17e4a4798162b5c5eb4a43896e)) (q (ReplayFast.packedGroup 6 0xaf416b4cbf88fa180a5b4cc5720da41cc67347458e8a013a3b7ccbf16d21dba3d4cb690f510eae6ab8d3d075511a65b484688e5b32fc3964771997e1dc2135ccbf04d50cd669e8334887734f46ab843a8e1734f46ab870a883334f420c470d9a7a355c386413b9a7a04ea2bbcd570aed1d766ab875c8017355c0058ec91dc114de5b48536809f2da40274d81997e3f7a6bfcd571d8d35f66ab8ec49af732fc7f04d7996da245202cc0590d8535de3bb85c30f55241647b89049aeb010c01a4d73831e1b226b8c78312290e2e6ab8cbf1a7a3eac1c54a8f96d21d1c547480592e220126b7cf031d9e19b26b6cb87109e2dc26b5cbe118a1105e6ab8d3d083215dc54e84168db31bd436c4d698cda1c9e39383f09acf2e3c5b84d6598b22f846394d63970e2dda6b0cb8515962dc26afc9411122207a259c4b30819357604f821498f331644f68c7896d3315c8668c17219d19ae778866a87db2da4629425398b22b5c35b424f849e094c0994219898633c425842078432081a0ddc3ed037634844e64d5b839e313a6acc6b103de1c4a3f3c18f0fcd355e75d88991d79355662c8635079a18826a9cc5907ae194c56e4d4d98b21a0c1e6854493af3efc4eb8fc095bb316456e861e99a7420c7fe9073201e334a2ddc5bb1a9935468098d349a9f2ecc83b472198b2135462c86530e4135362db8d4b96762c1a6a4c7290c99023e05b83c7011d2d5e59d8b569a8f10dc64684389a8b136c1e2840a9a870b7c0eb82c101aa1a1415d4d41832a084269fc2fb17b61c025fccc530baa0d9c1cc43fd9a7a0ff45fc4d3d9bbe03c46f04ce99db23bac67445538ca6154a69dca811a730cdc38d4d37926a3eda69acc6917e926764ce89a305f534ae17c80b7085d33865c28b0695bb33842ec489d9136227417d43fd87fa04ec56e8e0a947b1d5c51e4d2590a61b0268ec5571a3a1bba420c7811081348e1f88f011e2923fe47f86c699a707d48304431885e334c21846af8d5e1aca68fc9b903e9346e0af84c89a2f1c941064c9d8d223272660c401010210221f8ccc107e11936660864c87ff33041ff476799821d9a1c4ccc107110e2e660838a8d5f343c3574d1585fa136c18b84069a271de45448a788147028c04f82128f5341b462b844920ee1ea42348585210d342e16e82ae81db03b403386c29367102420283171365341631786331949340e319869899231a146484d0188fe0f0423c4cff80d6279a67ec50f060a1faa492cc4b15221b9c376476f9f3a3ee467e876b1fc21dbc7f887732002125480987a318d224942344cfd9f722ae2272cc5913da139267dc06d129d33de626804b025533ce3bb891d122933be5678c4493133c14335868d131133b6036832e96870acc2b28b4299232b24648893899d73a944438ea699d33c0c766866c842f06cc10b86bc99cf420c2c24ce39f7e3f0409889c499bf28dc17d89a114e91c163828cf30d79337604d871099b7001417f48a5859a1ac20a7c0bb11d502b6056814e9147228c45282fa99b33efc2d08fc099ab20ac3604ccf8f220d7a665c897148d33262f1858716ed33161e486b294bf0b046268bf114bd330e5ff88fb11d5330679182cd1e41065e0cb8e931d3532fe7eb83c91fa9178e2f18c52997b1dfc4204cbb903225d457ecafd1a562bfa65bc1b905fd32c6629832b087204bc1d043b5876a314a5b3c5c50bf61ada238c48316cd037662582f901ba11c2657cc4d123626aa51ac1d9146919a66258491009619a2656cbb506f132ae5808d191609329e62781cd07093296122824118c514ce565853317ad328e5bc8d0b16dd32861fa8c390d91304673f844d189a3abc75889931d220faa2b2c56505652eee19b8bba8d6b304435a4c9f9816225c5f08a30993b081417f4c9b982e1bc264cc967066e1c02297c00102f20fd42978c58992f0bbc16e88ec903b25043bb881c992b0d7c4a08a498eee245229cca490a7131be1bf83848bd305d42f446f78dee0e6262ec9691115316e5748c20963b07ac62d42538496094c26d45e98cb217a2158c2b1192a0ada49bcb87126d1d965f386f28ec31d943b08ef71df23bbc65d8ee293bf30e431a862292cb2f8457f47a1934e2dc23c5cc5117c207b20f5c6d303d61bb2168caff05a22c0a3c3c7870f160dd23cfcfbf13be3f0216ccc4f088210f43f482d888c7118c3d0442188c61e7a1f8c3f108410fa61f48eb2832f065c75a47a1963a1e82224cb1d20cd111e223896508923e9a5afc4471f4524d62238fa088af409422b493181e631722f1c5e3189d0b364988c51126a0b346254931989a24c4628454196be150262ac17f18a930860bc8c208fd71aa417c839d0fd52d764f68b5c980b2a44637495781ea037c60247f18fe23132163c2c1058e255c35e4a3581a628d2649c2c1058e255c35d4a07940e31424f2c91d13c9215e343885681c316ac0704c8f913e31421b7c36106dd0de6006837889c705ec2714a2f80ce28ba3a9c9fb0ea52b4e5008ad289af135c1e183150c052b9e5738c4e8e972254397874b0d2d0f6612f80f307b21632645c89b101a21243604c8991320ccc48782ae813b026c04e444d8e921132643c2ef12821382619c8951865162e2af858b1252130a642c9a7134a0bea641cc090d5d31fe0a68c95028d31f65c689e898f725d45c289c698f3) (ReplayFast.packedGroup 6 0x8146284e418fe22642716c3ff088d115e80784569863035471640d781ae30c26fecb5f1f6d09966fe8cd88167099405942058e7e24741024e3f89e216cc5dbc47d176d32fe2d98cbe9c7b2a8435a4ab197be373a32fc65f1561291639d8a451439326e60b8e3d1935384e6be8e129c7b0ce447380bb086d38ee17d88231c73204457f4e378b8a2f7c3134a9587ea0b0415d48d58c9e2a52405c891120a2352225c80b0d811046208844a9c1330b47044e3597f60fc2719c7251a4938c66258a910dba1ffa3a7c73d0e9e1b42717c353186138b616081c91c1138ae09d83ea9c533f346be466587ea19921a0cc5111360d026f4c89119e537467ca8d808893403c83b81f50891373e5618b549b9b400c8094db18172052a6c0c6511b021cae7d5872a9aa3400c6a84d7b91b22352656cc0d146126ce24889b29943005c0098ca09933004c00a8cac98b705d40bd8c5a95b7266c0bd8c98903b248c40e480982de37423b3cadb11362022223c767088d0e261c484468ed31d9c3b4453787121da2211c5370845104629b84108ee335ec3b84d7f9af63fca6becd7b1fe10fa61f48d7e832f065c6bf43ff9e360ffa6baceb11af9305e60b8c569aaf37a46254d559aaa31626a1c3711aad255e180850f12ad277e4ef8c588a5f05d429747ef91321fba69ec8391b9d347669e8c4a8a4b03c42924ce784c2350a2a9c55318b117a60b785e898ab060c62a4c2182ea3082279c83909e533264f78dcc84c7137c1314c49958e36c24d0c73119cd00d60698034843308646254841934221020ddcd1d18ad06b60d681ba914f2e3c6644835914e2b1c415883483331c940cc43e580de0f921f1c06f07c51be60378c490df10f6e03783da813b01dc032809c83ab07546ba4d9d8afa36725bec8b306bd1dbe49a866d0edd0c963ab8b7c86170c941854e27893a052261acb19034a30d21a0c34118a1389644889148e4f3c043934e2384c20b7c33247ff8ffe312a70eca9f14e5386e415889311d5386661c86209c2f1df43c082fa9c2b18d43134e138ee6400424a901318d211a68368c5720b616142344d9d933a367417d4c3f95222e2461f4e11897a30122bbc5770c9d30fe4998c3e8b17162c6254e0f9502267c53b403d933e2a7c01e4e0d953e28dc539404f8c92013a6f1cb8f19922b0263bc3511b6d26d64da84568427378c6954211842631dc1084345868a35f2608cc111af936067e58d809bc72e144298855133a378a6f5c6871bd52a563468f0094ff313c749899307151a6e5c48933152918961fe896d1be9059e71081671c3d15a64cf8acb14fd013e2b486250a6e1a6c211804f07ed37460bb8dd09aeb03ac6ba425984b20bf2704c2e305751f9e0e387e692f7214c1af899d12f5381e48288dd11b208ba702c81b10ba0bfa701c8111611380660b8c0b1bff31641eb8adc9bfb0c246714729970a2b045bb464d8e52193225fc4bf0e1137ee42282150e4a2bfa6fcc0e701d630b40c78ca09be715fc1588267185937c64cf8c570bc636d2131c1c704c537be62c82610d0e2b72092c28f05ea1ee4384407180e20492164c241059137b622490769bd712a41a98da687cf01bc1f34d5598723552394cdc70e5136c64498db09bd3314444a877d193a36166c286ec9bcf313c74989930e15021e73f8c4d189e3a4c4c980869bcb00fc6254de38b9a2de26f0ca81133e29ba6efc3c1026610e2533c36914cd377678c83fe9a5b3abc6be4d2b96e634b45b74397872e34aa6e6c7351b99376e7e48d8084b7012c12d4dd985d20eda6ebc991093a36ba6eac3951005021e1f5857680f701ec04384329ba7013402589c69ba31df45dd4dcf81ca13ca6e6c89514f50e3644a838c874f0cac38e434f874e0d3a363c829167a205c47b86c68edf1c9c3b74dcb8aee3b626e4c1f50f51371e2bb866c8bb7136c2ed4dc59f7e3f043cf89db18c9370e312869b009d37067cf8fb29b7f3ecc7fe826f9f9236047f6426d84da09bc2174ab3956636026dec55b17ad36ee4ba8ce09adf3b646b74db9976642ec6dc4d6f9dc62fec7758d6e8bb710e421a832b0bb50fc678a83f09b7341dc8438649151d36de198830a9b6b2b0453f490d971e2de2386c70d0c9903a607480b5028911a63d18bb3121a11a26d9c6e313910b26164820e8653245c48f892118ca0ca46524db1905631126d7c0af02950dbe03380d306dd355e3898711059a355a404c809104e3492131c2630fcd36b65f888a09b57204c38b4cbf997e0be26d4cbe3199500d602080349b4f0f5c24280e308f1369605c8b9e97df2a044cf8a7897d32fbc5f48c649b471c1c6324da1875e3e526cfc72b0e5936764b38b5094a7294c379492f925e1ae26cdc893112a0bea6ccc973161131ce62c8be318e518e66288bf10c71258e4c089629b2f0f5c242883e903b22ac40e4d95989a1b9c5c682029b2703bc4a4449987ae12626c8c2ef17a1362e6c58c509b1f2b043fe4d8d96460cba6c5cbf11b1320642ee4d87860a3212452cc5105f6313c4498811114a15fa292c7830a4936160d684c286832fc41a04ab39f56314c7cf8fb315651cce18387e48a9b1ccc2a64d4b92e6352a61ac35f186a0bea6c1c30705fd0166375820c805300a402c412b831e04aa6abc725042534f63c086dd0dd9339e44a854c85670af416a82b285af)))) (q (q (ReplayFast.packedGroup 6 0x3ace7598b729def39cc77acca904653bce48e86d309861b8c39c88029de3110c2024eed867a0e125dcc095177134be62685b104b531d662c89f918ea34bc56f4ee987ea3b9e61689489dcb314444f8c511032246c3c540b3812a02ca770c4b5028d3b7e40c8be116093b5662c83d71bdd3b4e4a68891101d25fe427897e9da3111480946398c7231421d1c017002211f4329842e8743314c25b83a319020e82765c4b7095a29c2764c96916a129ee4578a7a9d8f312c54488ac9d8b316444b8c0b09953b0e04d8404806700cc26d4ec19536319228dcbb505f2019c197405780ae146a521c43f0656290a75fc09902511a2e4a6868a9d2f1aa474b4d41839a350275dc23f1d75259611a89651022143a75ec50f193d3aee0d082389d732f843df8bd6829b054c0a64c99816a32625a0cbe113f22d0275bc94111512da662781cd0baa2192027d06d20c641cc5b49089009d081e0f6820705fd249662785d500da2492595c65316553ad662985e306fe0e64666cccd073515665c285588b6b124c2da45098a123ace6988b70825731342d6812a9d630c4475849d5845a0a0437d438793aa274c1c34eb189ce36da757c4ef0c0502060408077086901e60418079086934e66428d388aeb0b042ba4ead85f2139c755cb1318c12ea65d4840293831d246278e931d36270273bced71de22622593c99f164d31fe00f8019015e136c21a407d80fa31fc041807f080501f603b807d08053626628892d1b1139d6625873f150a130a6b1c3331ac538763bc8e1c9b5f0bec51b883a9aef110c0578153019d35062d687f099d30c7420542c985923132547d0870c922a3a668c6e7172a21e2638c48301ad2fae5c38b70969b12bc0778cfa948b2a445224a9383021b8c6bb4a8399d20ffa1b6c1531b5d08461088c4c81db0be41b680ec8beb314c1cd8cd107410eee1dd85f48913122454949f198b2143c34f473598a21cd46c542559abe0724626424d9d4a3a9c627825504991f2605d87c90289170662c88ab0b8126ee04f80c11699255648e8c5091bf08f417f45d798b227e42eb403d951227e401e488789b62e023afc4d518b21d7c62b8c5114ca2f82432c24300c600da39dcc4d09b61fa46a045b58b6a26ea345c6631ced0efe5418bea8407314410188391d1213547478c568407314462b886504060d5462883671cea26a4540868b0e3629bc39d80f1110e259c4ad806d096e175461481e1129e054c09b82311c4e0efc46f486598b227b4742486390ca218c4e348df86560e6a345c20306ce27bc4f5883d13da27c41aa8c510d1639d448d836506d626a42ea8891110e078407b8e25122a12dc34283f518e2369417782f50c3e171403680d5173e0aec60b89bd1c4e39cc05d8955000a23ac17f838711bd221e25a878f00da03c45d2894f060a221a4eac94d13aa0e1a6cec78f1c4927165ca8e4c910f02d43544203840631646288c5713da3a12366c8870d9905260a4811f09390efe1df89c49977121c6ce420399763aac62589230f0607844278c4b150a13542ea8685111e168c5c785ab133e080a755c0d51d5601b425a81e1129e30a409b81530a81047e08f83ec99ab131c66a498f931e134a755c78f109e314448d8e248ccb0b8c33245798af2047e08f83989ce70bbc7394ea9906a315a751c0d30d8532ee6288bf11976315a573c1a115cd38964a08e249d431e3c6af4e4b87aa392a558c9ed15613a7e13587729d3b11b417e832b07493a660d082fc9d2f28d417c4e959666150231cc7350c713a4643f8ceb05fd1af648d88190d79240e16a8902924b0ba4352473b93522a0453b4203989624943738bbd0e76080c2e58cb793d232da747cbf11975082662888130d7a082438b4c8b9056322a746c73f0c71150e4018b051a96150a55fcabf05f53a2e10b8b049d13316444f84e499772e5465d4e878cae12ca742cc59113e2f8c3564b2396460542524c923149131d662c88ab18e93a0e0f086890b45093612682fc9d032e1c5658afe99431b5c17f418d831a06746504e7b81121aa2619c791186539e654f878f0d4539de3798c649ceb312c39f851283bb07940ee4e73867a0e124e0c9c1153a34b2738c7930f222e9419b8c850e01369603682e91b492b9e1268ae68cbf197c3844d1191d234444754e6f902a2cf45814e6d990a29e2396c22b11151cae395872c9cd71bdc41d439f81fa049c1cf4e698dae0bea733c64b18c5375659b8b391ba9399632584b29cc716c433049c1889a27046ba4e278462389a056c1530159398607e81270735369625a8da49cbf018c1d68bcc83bb077417c4d7b895211e246acecd1dae235462846ad8d5a34cc34f4ce9810e33a2684cf0107fd1bf65f888111af633ba224c6491fda421c7fe84488aaf1bf468485569cbb0d7c62482fa9c63312c37187d90da51dfe625877f1c61396e37186d284a731644558c0b04a539666248e57990a34aa00dc01b003200744c84e559f9a1dc2729cd490d1a314221dcc5108761a346a44e51847e303a12dc25b1899001e6e280070779393e34289ed18b139364ba89c683a7239c0e988ee9c970d8c6db4e4984d2039c15a4bfb8b8a281a0e9c1d3045d22fe671830719b1108e76b8bfa845f1bbc11788bf05fd0fde21183f69c8f267c5b94e45923a35c20a6c0af0299390e1fa8c30840b) (q (ReplayFast.packedGroup 6 0x24c05386c480bf017c19747158b8a2efc38a44c7898e315a468c09b0685208e628873915d919863548660898f131c34289111226314c3c887930f06208c62582e300da05045498c511c863114468449f96762412019c03308090296052849e97430be41ce8d72898f31443c88c590f26131c5f08ec496fb17147624b67950239325aecd5b0bc615aa573cc4f03960ba403386a095b720645c3882e858f2e1c1634aa78d220bfa041cc090106343c3594a93867a2eba53dc84d107528d662c8acb0c2528266268d5b108a1fa462741218ca602e41748121028e01e417e499182c2033a4bfcc4d107a1aea3afc37512fd145e1e68c708957312c24e8ebf05f90b263988218842332f44e740c78956103203dc07b1122314203dcb6b00f60f141e485c118ad01ee4278c4f189a356c2d681950422136c5b58b6116da2154429807b109e0b04626407b92e2292c5d18b811516124c246899112f2374c164820b041e1d7c28b8245018e2f6c2878c5918a6275438a807b0a0e19e463149d58c86399a063ca4d08e2031c0788dd692e3171431a89f08423213c6268c4f1ab6006c42782c1189906566268195047e084202dc05b05f1251662c8ae918e524663428596921312b468043e987d23a940cb83591cfe39f46598ea6911b313c6268247111921666278c4d039e216224bcc4b152e125a1e5cc4b009a0f2a37ec8930df9236e74c8c4e919308ac6d7486591563252008c0111d55211e0b98cd481db077407647f582fe2a4a104c20918991f764648c4c8fb727e465647c98d0e369a34dc17b1df919760b789d48b6b27e41e48c7e8ad721946274533958a3b2227fcae7189d0636007818c88e70d54731446b9cbe314a227c9451c7910be4a08de887a7178c5d0439798b215ac30f439198b21adc694869e81670f4c05942d9813235da165c3df04d2036c048426d859616d2131ca0314f507166a08c4c83230f74757418b85de1f220b2c3690fe905061b58a3482532f7434d411b82ea2b6a08cc44f2011020e6418c588033007400c824c803f008c00f824c8027313c2338475002602e4174814500da314a009c9711e3a313c239846b08ea26a462b839118ae25c4627847308ea26a456b842f18a63c8c78e89a918ae2b5c233846108d611d41b1836900260be4041836306d2004c17c8f231e3a26a462b8ad712fe3134627846708c211ac01e83970252026c08c811b0132314444f891d032208543f287e9031504a64d4846b08c2119c78e897118ae3c8c1b4836300260be41cb803d189e0c1456b897f189a04a4531814102ca098c7448c50828326a456b897f189e13fc6b08db5170a2a8c78d88550282101c6a3897906722c1c5698b0d0a6504a6689850f10aa3582041c08313f230246b08ec91e362df4518408393522b5c4bf8c4d18960b640948c4f034e0714136808300f2305c6288b5d113e2d9c20241c598a22e140e2442f9a16293c0e488da872331646a986530bb22b045c285c5085e25fc626878f0f8e0e44628442f949e342a1c9c78f072320dc76388a085b3313c0d389a915ae25fc626809918a2227c1368b4118a207145c2426d989e0e4c1c8832b0fca08da0e2c89f060a2b5c75988550a1e197405c842e83170cac6a3416595ae35846da8bdf10aa36ec5868b0f18b614ca0a0cc4d189e21940d387e909b608e411b818b0726084413681c5154e050467082d912f2059420044ff989a1f9c0c7853d0fd2084427f850108010e5e54483050f1e0e5c54d87dd1a26143c36e86d3123a31421cbc30500122b5c1518397007a2a241828ad712fe31343c78c4f0fb6246436986dd0a1e15a42f1886518a2227c16e865d1d76176a1cbc84715120c140048ad712fe31343c782a3189e178c4328c8f1c6224243eb8c51072e198c16e88a11d76136c504484796de2154287884718a1323e48e8c5092132a2418280090f1e1b4c36e850f18a2211e56b889f0cc61a6c6de400995422e7400446298dba143a1cbca890f1e2b5c44f891d043234743ee87db0a1e344c5508dbd0cc618a2151cb9b108d004e7918f1d1352315c56b897f189a1e3c4b88c4f08ce11cc2358475016e1b1404d82a312e211d405b846b0d8a004c1b483631e463c744d48c5715ae25fc6268c4f08ce214c42a850f191e2424049865d1896344c01e8a43072e0b7479242a39d662dbc1518b890bc62e7416e82bb0f8e219475d82cd1896314410c803d113e286426786530bb53c963f283911d313c8e78e89a918ae2b5c4bf8c4d0392313a4b8c97106d2314a4b8c97106c6314a790c09b0ea53c7e3f282109e3b0d9c6294f1b97c231426dec6631b79082e1058c4c9e332b0c5f088708be7305c2f94f17819a022c17c46ad8d5a316278ac6851e2713544474f11873a223a2a7cc4d171a1b9c2a74f0f8b6607e43304efd989a19645c68efc9e17120423d8ca488b325e4200444fa016113c22c4f09913e2f8435b431186221002783cc5117c2281a2f2cc4b05f626742f286dd13d2170c36946918d223142781c06309a53c0662782e30c6d17c66268c511032225c16685f10366241277fcc4d125a26aa77ec80d15793bee257806d166533c62418095080132f667889ca8d231ce434849d593460d7c65e427993aa09e44e74ef9989e07842ea82dd1d3300dc11c80631d3100c611c80310709) (ReplayFast.packedGroup 6 0x1bc2f1838489db2c1c6838b0288eb29c46938a6e87c3206443c43db933e2e14759434d90a63122194ceed188909b63eb87d914322f9c45042218d8a3162072c5e318dd0116075804501ce30e462c8c57073a20e415482990b82280c500835f18a612d4627806d133e16042f18385011630b401780cd073101664278a48805f039401782f8808b016423a804482572a442764045808a314a080c739043103ee39c82fe81472e5440c8abc808b011402c89a9055a0a9406a8c4b16962154429850f12d9011605187b918ae016401782ad05520a94078828d04420d3462882a5055a09b44b6805901f6315c0788329008a246c712404586ca16f4095810100890d36625842f18a1088606a80e71352312c5a58a8912da00ec628896d15ae312c544889f123a39140948221113e312c722891d151233f436e88410da606940928aad0c820f6a110ceb3103a2dbc1518b8f0bc60dfc73982210dd61b741068e330a1d088617a86d303d6049414782211556319431f84cf0d9e030c661432995ae227c1e483c50d661fea136c05901f60d94051802f13520ab415482a501e22aec33b83e113d627bc1e48c511122187c4a0842f10de305c6258c4d01b616f45d0830502560cf419b804d1a1e1f141a640fb80b226a415682a512da03ec02c89a9054a0ab44b68c5715ae2dbc2f18c4f01e22aec40e8c4d1d662e245bf8b8f01462a6c55082a905320a34628826d113e389448b8dbd18ca0f242678843192a0404246832881f7312c3158c50814701644d480f114e22a2406a8c4a808b313406d802f05520a9414683650fd616b45d0812b014603ec0228ae090872b5c75982a3171e002456b8c4f18ca210c267496d9c2a316240ecb8d19a91ee602c89a901aa312c3b7ca8901e21d4c6938a708d77143c5a5405980b218d462c8c5118ae2b5c5be463987fe1dba02cc05901de1aec62c86390f720354625892318a603c45938a89133e1d4c5de80510076349c1e48db718a230b444f881f060a04942878c35155a197432083da8f7303bc06a8c4b12f20c7418a8c2d15121d4c5c683050cb6143a31ccc4d0d76316407780d518960ab415480f11512267c028803b06be18e45c785ad1d66315a31cc99f170a354c565863916f51d4e4cf8b488d77314c02c80ef01aa312c15682a501e22a244cf8b49078a1884028803b00ca0d7c6b04059855a0a9402c8c590c6a189a02ccc5300b20354625405980b2314213cc24f11b5030e31a83c5018508be2d585d50b4501664b687530ff6313c15282a90f72315c56b891d01e208bc07182190e621f9c432881d128235cc19e8305133a1ce435d889f1512217402c8e310b6e0bfc13c89810df525b64cf862a8f73207462646bb923a08bc5c78b8d1a4218ac02cc0e3189a0aa4078828d0e662a2449886d3031e0162315c91d1692280c50088648187194c315409f8182027c64040bf818602fc640422f845e2074626422f98a2315c56b87fb0d761f5c3ec82a9054a03c444f891d189e14fc1178931062a227c4b68db6845f35cc3f3833d128230945ac822e8a7f227c5938a890f7214fc679496d87ba33124b2cc4f04863c0a3a9c73312611aee07786ba8e670c5472546bb8d760ab4078873318ad14fe42a88530a1e14fc38d87af119a3072399ca89133e014401d835f189e223c75946bb903a313231cc5e30b45172e3988752844f2a2462686e712362ef428981eb0e62089c5448c4d0dce246c4bf883d102620342e5822b196d18a637386ba8bf7247443289f31b51163e36e8c7a8adb24f41d845318c6a0c7459f8530876b313c239884f18990c6e4d3834c826b314448d8638823f1b8c37582ff0e6637ea03ec5e3179901965008a0300ca313432c8bc9178e313c2ea806d05c607841c2833d0ada143c36d8eff18a1019662781cd0baa280c5008bc91e02315c34284731512267c03689f9096a2f1c5e283c905c6134c1188a930fd204841da89ed13f201b42ea81cd05c6134c3f4868508e612d45e383c916b6047c4f689f90fd20b8c342847300da12d41e48635111e16b41b58065096a27b41e4807d166625e4073823519f901963f2831b0656100c21b85f500ca04d46c18660823f047c3f28c7f0bf601f4628897912c90ed652b83b506722e445b0835f086e183464d896d129202ec62880f111d6233c70343b5978e2dec5c2411f88e62a244cf806d0baa27e425a83c90656047c21b85f50b1e02d41da866113920c143144d83831e14c26bbc635149535a604c8ef0908718d442189951c813596543894c9aa7267c6b04d41903225fa653cca704ee176a1b7c3fd06de37d24f0cc4f0fd2320223ecc3905f211f4189c3131b6d07660ec836113c1271636f89c49a5331645618d6497fb2b045fe4d1382de08ac53d4d0f9d6e3644454474f920a12f43a782fe9a171cf43684b47968e314a66ac99f19a9010606f8041002132066278239190208ea66ac84f1d6532f643f8d83049930964558c2499670fd43154cad9402280c28786590f41325633e8e64991f27e404145578aae315a641c2610847314476684228d330b1434c46c595961b1212dcc4d0392096a638cc4d10322e1c56d86591d15316e1338d72981331447668aec97bf2f6c2994aed9dc61a346b4469f878a1a7a489c4871c21244662c83f50a891b165f08390814f))) (q (q (ReplayFast.packedGroup 6 0x17540ce8355076a11cc56085a3135631345c780e10dc2206456d82170e72202a0cecc57004e027c15682a9170a313c4cf85cf054a2a2448e829901e2182c4bc896f0cce06740228c57013e2e144cf8a8901e203544678f19123a208a0cecc590c4e208c27b83c50c66210c17f8003119e03fc08185bd080e136c127819d1901183e2e28be10c4d182e62b809f133e0114544891d12b222c404f8c57008a208c41345cf855a0a940228a89123a38dc4ba823515fa25644088337180a208c13d409f81aa312a016cfe71f562d7c1f58fb704d62ae482d802c805f313404f8e50804f009c62c802f09de13c461645cb888a3f9c85d905b01c6406c24a846918d2404c8008d7d1f9a3edc6048b5e805f267c01745b99bc227bc4f5862a805f20e45c28b7905320aa40174593834213d2017c5e301d6039c367802e8b131cc41af44f58ca613d227bc5e11cc913d61e285da819b0684627402d9fce11147094027804e178c2ca8568804f039c27a80cd067213dc0138c5709ee0c1401685b918a100b66288be1001e0c1441c8592804f20e4154828d053224c417c85bd004e00b46258ad3133e2a241c2803b12ae0cf41af85711a4a162468b45b998ae05bc75e45939816184c52385b31402335227bc89f18a113d61548299005d13ce4c28d3e891b0b0c33985b91a05114e6648a851a710fc61e282f907ea2ee21f5c76b1f563eda1d1c9770a2d034e0698e0b027630440438aec864b3b3473b42d9920a203a0daca9b1da506c603685d50731034e0698df707fa30440438aec81a7314c0698c50835f25e418b855883370c3419240d3868a2bb404383fd1bea08344a087770362313c62b80d3189a226448e8cb9078a0fac0e7885310aa09841348289052a06bc0cd8941189e073c000835f196e1d442a8880f11fa0b64758899f0745066e1fa8a6703aa00fc0da8bbb16962c9c28787cb0aa2203c47e82d907460d7c2be822303362114504897117461f921f5c8991c890e8e39889a1123a313c54487f505fe00143f28c8104fe1c542a38ac116890c8625a80b906620e8a10ac3fd07d5045608a832e8363003c00b83f4835f314434885f311a5066604c8453091a101a0a9c153015e0542069c08d0c2e18040cc8321068a083457680870276382c1fe8df71bea22646298c4d189e28bc2cd89a90eee0c040b28b270a6a1f4c16080d31776214c4aa8d7081a731346278a2f01a600fc03381cb10722e0419287e912a6211410a8d3d154613d44dd8237036206ba192c023003a221a191c96f167613b2190c32106460c9427783f4864b31441fe8df7123a04ec7058777133e182c30b8c4d11320fd400080cd18ae313c3f78d5b06be172c38e82950fd20a046da4323868a0832190cc11010e2bb2140c5e306fe134a0cccc4d019606641fa81b51822021c576420d9e1a320c1f841b593520ff46fa8a2f189d066e6288b85151213b44e788b1138e0a04482879b0685066606583f5189a0d14576808707fa37d46278a2f007e019c0e5860f0c4a04ec7058d830c16185c0da8023025a313c62b80cb011a20e444c826105c60a2460a8325067a0e142f1859316f22e3c106850b09e606640cd84f6836b31341a28aed010e0ff46fa803f189e019c0e580cb011a2ed430786251b06098417182891826313c1718c4d145e00fc03381cb18ae365405787e51aba31343f280cb035e06d40d8832309ea265c27985cf064136561c285e30b2636d2609c15102a612743f28d5d04752b9e4f18c1292a7313c0338ae705d202e44a9412d81fa04b421c4d839b0604ec70583fd1bee12b429a4d919d3634b26c1cc11010e2bb26b9cc8307fd2bb66288ecd11aa098457642e782662e02169c3c501010a4e173829305a631926b3c94312992d6e5f08c5715862d6a1a7c023003a0d3a693c32b18a5157662585c30ab93486562875a8dff315c37d8d310dfd31f63738c7c93a3267c6268b8d163921d65448b8512d21b8c43a89d099e73bbc782475381e21d4c6938b2699c3267c23a4b1d98962a243738d950fba2c7249dc93b1229335e2d984728cef0d9c33b4cd586be26746b04cbd99d632f2570cae1189533160ce823a99871cfc3d54843908622446284cb7923a219464dc73104c51bde60b8e04805f313c62984b500da0e6437b802e96eb2dd475a4c6f81ee2a144d3833714e5306e41c833d0df52fee401855697bf33241a68c8497930c3c6824ba1933e36d2295cb870a55020626d82fd01022ea21a7c4db062e0d3a31ccecd11aa18e25c4c0ef01e22c9c06a8c4a8adb245c2b64b7d98b22cbc66b8396904f2b0440182ff12de338219dc82718ad09fe60b833d04fe0cea3fcc3310ff12d6e60b86530d6d06860d0823f19012d66392820a969327bc2a64b079246314444e88190e621ac224cc49918b12b8678c87d702012aee36c88a08107020c62c4101923a0402555c923149118a63148c4c94af306c54946c581aa312c07786c49493213c6b84181830a06044504a19923a208a0ffc9410eae07fa421cbfb0c41209e4148c57167a2b0437d430b861a0c2a225c8270895210617d822b17bd1156804845520151fee037833d175d1ee64b782fe8edf1f946264589907216246b346f781160e12367cf1701c91b164cf876e8cef26a46da40318bc600c231fc5e30ded18ae1af83da8b03) (ReplayFast.packedGroup 6 0xd144a98edd071202e401f85928713211c2118e2c86df382c09d836f1b4a314a1b7ce9307d2270476e8953108e108c716435d9ae6111a156cc4d12363502129cac31d8901667498c4f1c16290420b401380262b5c62b40139d260fa402c8f0d055a01641298012855b243c1c48ddd108e3b3476d4253989e0b740f08f0d1d260fa448b80d507123b346ee8edb1cee2704629835505590166009825300b2270474983e91dba254c256835d0026094c02c89c106de0f5448d889f1d26313c7508e0b1482105c6fb8a4911c61adc5f044ad908e108c71644858f1e227c267848500123b02242cc6507ff29f429643d5989e078474983e913823b744a9868507aa09847508e93189e382c52080d50d56105c6fb8783164e044c25b8db087ab211c2118e2c86bb004c1ae861318a5016644f813b07fa382c6fb877701aa01643e98b270d120d74484436f9d260fa44a9895511aa38b2129c0131d260fa46278c4d068a254c25682531d260fa41a28edd12a60dbc00984ad10aa214c1a28c5306aa184c35d8df707fa021c46a436f9c5a3b3473b425384a60ffc7168787098e04ec1fe836f1c1637dc48e89590fa62c9c242835d0d120f544024787810e23521ffc3451d260fa44aa883f010d004e74983e9002637dc1fe89c112a6265c74983e9002637dc1fe89c112a60ffc3e48e93002637dc6278a41082e382c4d287871abd2696427897e87ff255422388d507fd265e0438955088e23541ff47c99d260fa40098df707fa270476e89531e1a0e246ee8ecd1ced004e44b80131aa5094e74983e9068a3b744a98ee3108e20fc541844680273a4c1f48013068a3b744a987c90026313462781cf095a214c42a86bb189a0b0471182528f93211c223842307fd094e5f0825318ad1aee4cf86ba895b3a4c1f483451dba254c78683891bba3b3473b4013932e213c4d28f0d1d260fa448b83891bba12b4428884b002512b64238ecd1db5004e4dc850f095a004c3e48c5717c21ab24dcc99f1512143c38d49a59e1a3a4c1f48e0b122e04ec1c489c11bba3b747668e76932f267c6b0478593fe1e12146c761051926266ee8388851b0a341c4497f971a25c64cf8b7092b3225c1d8495782761d2241fc13b07fa382c2178df687ab0f5441f49559dba3b6433548479dc61a34679480d912205dc424880d108d254e0058edd0ec1147628e8ade92772b5c2e0492b9dba3bbc4c447f99c16290419a43c387861fe2156cc53189e01b425a82ad0a81245e00587611d9a3b6a487cee300161d8c3b0868d1d9e3b6a469c0af00f2051a385c70b1ca522ae544878308e91c163828c4c814f029c17e437f86fe178c6278233195203923c9cc4f05de0cf477b41b18362314a338c6710c391c1e21f8ba28ba731443c987911156302c2e9882b10a61c8a2e9cb311d7110362e9840c893301b46ec43cf90722b5c24c40a9924e1c1a049c09301520f3c12f8c2e915f24ac3834887878a221a43acff9137121165f88d2090872f845618f1905fe346462a48279122245c49d48238dc606b4374480b98a21cf46c547ff98961b9c0f547ef9122250440d47e39326313a3cdc68517a51dae5e78c56829702bc03c814a8e3b31641eb8c40826b2b3462885cd113a04d238ac48501ad0bae17584f686231244188404385f2010c756454d915e153236acac10bd51b3e60a8a3c8ccf25a417d4639803a35ea318c35503c208ba315cc4b0e72144a312c06d0a75185e62c8e891a6631e2309c689165916fe51385be8c1731340ba816f172a1b7c4bf45cf895e03bc1e684788b972e6c5bf8b7a8af7136c17e8d270871130e627806d175d10de30b860117510e8677a838482a33eac62983eb0eda368449a4061a0ee2a3a01fc15500c20542008c2f90d5200fc008429998a60cc414c42ad87fa054c6fa42a9886e1c7405d8c1711cd0a661b28398851b39dc6ee42178fc61b420d0cecd1ced06766268b8d157903e662781c90341038648d891d1bca313206ccb8512d215ea04fcbfb18ad01262ec8ce509f500ee544803a804f302c44b8ad709c618c200ecc511d260fa400580d913823b743b08c4f013e009c0228c570b0a41b482d8b89096e1b147fc82a9054a0a64156891d0c1e03848478ac101f2315c1a682ad054a009c307801d1582027c48e8b8901e2267c0248ebd16aa05bc0ba86d514b230d406a86d280933a4c1f4800b01b2270476e8761055a2e24362804518ae009c04f82a50c1e03841a68049010e3b643358299055212dc129801d0006313c62685931ade0ffc2238c0916be0fac4cf8445075e423c48e8ff901e23eac7db8fcd0ee21dcc54483db0dc621540ce80f11776038c3ff419d8b96361443a858881f33e545448b8507b62074551899f0302182c487885510a6313404389650b9e11144b489f10b263b647f3835f1dc619ac398868d1d7a1da485d86391aae038c80d4049958235b44d289a7160e321200ecb85008a315c15682a5004e183c45080e118ae2b0415682a5004e183c04f891d05520a345c48299060e061439c801d189e0674017401d88da085c1d08c4f00c6007418380f112ca1f9402485e3010a2de407c87ed14b6130a1d0c19d1899085e183846d01c2315c5608c4f17120bf419583a113522dd45bc419d9032202a070c2ad054a0114013860f013e24746278c570552)) (q (ReplayFast.packedGroup 6 0x330a1e3ca1918a10ede17d8bdb130a2082117c4d5045d0ec61718cec86c30f1448c42e18d0e254a0cacc4d0b5a06546bb42a19896301c39c86e884ef314434882cd123a37ca13ac635196509ce4d4836714e109665ca8bed150e24ba0f9cb9d0d69071606a8986834f312c38986b1111208620c4c8ed0f2623aa079cce318a5038662c89fd15bd031e01e8714816f38ac6e340938ee200f67d58fb2804b010417c4009803a00f465a825f04ba315c0128c511132098430b87eb00d21aa40f48c590542313c2ea806b18c22b5c118838501c2175c26d827704ea10cc1e486ad17ba024c03d83b1127a0022049c78f189614fc62586eb15120d72034c069076d00f600e803d0f1e1264627403d803a00f424c8c4e807b00f40478721003a0f1c2c6809b18a2312c48e80250a7e086201ec4d7003a079c01e86a905f2024c6af8c508127313462785d505ba01ac630827305750026004899f0b96121201ec4d703ce315c0128c510e42227c4c4800f09b200f448d8c4f0baa0b740c481a70fce1a94392823900de0cb42118cfd0d5a1a8c5ec8a9b1542152c4278704807b136462687e7189d009662880250a9a312c1b380f30d120f0431c8997007a31344c48c5715ae075c06381f3123a105c0e2847b0902122462583c1189a12a405b83d901260d841f786eb1a8e10d4594820f0656191c12c41c585c226241b384a9132e03cc00e83c118ae1a2401e8ad7082e00940f48c4d03ae313c2ea82dd00d6071465382ba85c33c44627402586ce03cc34483c10c7212a44cb898918ae00f46268ad718a2105c01283d901260fbc6a3832b189e1f9477c402586ce03cc344803d189a0a140eb82e10aca00940fb853a8acb00746338c4e85c33c4462740f38d120b840798939189d03ce344803d189a0d9c07a80f31e22313a170c25d04be0b8407a87ea85c3097c12e803d189a1a240eb83670aca1fac62785d500d63184139c1f7006d031e344865705c21744063412f865617d2067c22b12c60bea01ecc510a9a312c4c483c109ae265c34484a906ce315c4968587107213644988479091212043738361073a079c0f485910ef224245de809b0fbe313c2ea82dd00d63a1c01e812f070a08c413c85db05fa323413980ce8b0f07cc2c38c4e8b2312a405c806910ed0d861ec809b0dda29a460583608b0f0d9c2ea8e8283e703bc0f98499189d07ce344836703e62a2c1e08d7a825708ac09582fa83e716b46268c51134631442d68c4d0b5616a45c789970d1212a462b85910b0e2b5c4cf8c4f05ba3a1c4c484170782153413c8c4b1a8e1de449686e718fa1ce419c8787115a0bfc5b281f29347153428a499798b2194c76a41e983d201724c4c2610f35256625b84a914ed255634284d50b4518a64768e731a2105566268b950c51017e0aa805e825f0cac1d2812f1a8d01562f1823100a90ff61fe8d751d2608524a9c0ef05c60aba1d0c3a1189d24ee628868d1a4517ae30f88390bd524d62e28be10bb1082610481ed12570bfc4018d98922f25bc5ab427984f2313a487c4db080910fe627806d05c608c213cc443087e09e2484c4830912145235bca7d14f1156e331855b0d6d23fe6e38a9d0cd9238e1748b3491ab0f0452540c19a5e03045a944c3989e0b8c26142ad989a2e5415646bd8d7a31322e3cc530d52171c17c42ad8dbe0ab21d9c06d076521ee4ba8a81139d20fe628873f17e236223f1cb3d10f623fa03ac6e715122722038c07500e104ee09d8d751d2638aa3aec44d1b961f8c73e428d8eba0a32411c00b0c9e1d844238988823f047c62645938b26313a3e4c9a315750ca656383288f0f2c74626433592ae0cd23b8cfcf1af91d267e78d7e8e2b3f3c3b843eb96be0faa357cb5f1f711aae49a83ea832f065c76d464f832e3b72005c19700150eae1d5864e8cdb0eac336444d87563b621fec3fd08991a6e1fe8748827704ec22645fb9de6312a1c4cb9507110aa66a382a8844f089c62543b5876a17ea32ec84f141118964118c4a8b9f1a1c2e74613802a3ac2017c02f189d08be1aa822e88fb139c23e45bf9d1a31422a6c3670c2514ce4f68da88a5b189462744cf86a61c52256cf0918b104060808c4a86270d44189448d8f062c9a225cbed17250d5e26f8c5a80830d5c020442382e6344a20bcc8f18b10f5649d8c5886c31abc62c402981d60d840f48028876b27d42a6435d8b7e312a024c04918b10d3e247848c83430cac1a7419d958e112a0c6c1750cb9021e0bb869a80b3076c0c64013802601646fb83fd0e92065c6088953010e255446a8e2c80b33a840098df707fa1d240cb89c1033a01644aa419d802637dc1fe8749032e27044a98e2d00b2235201fca9f17b629e2009c013189a2064427819c8027004c62c803f0d0a06841da87831abd06867058ce702761d240cb8c4f1382243c6188edd03420d721dac01318b200fc1ea83b518a50fa65ed8e78876b075c3428035085e0ed42778e43189d0f5673f8359032e00fc0098c591c16339c09d8ee3121e304449584231c590e2640c880312ea2fc4584436f933627dc299403f8026313c01f8c590d0e3a4c1f4836f18b2215c626881d18ad0dbe771890f06de207462b436f989a0d14618892b06b900fe627836f00261e0c544899f08ea2c9c25b8e9307d2313c17180d518b2314c7508255189a) (ReplayFast.packedGroup 6 0x57c232845f022a01bc0968c571282049a096c07700fe120c54b846508be0454037812f123a1e0c0af806f128204b462b412f9282117c1208245090211ec62c89d508ca11841778b3319621f92093c2ef1666262c197818b0fca001460a8126825b0bbc599898b065e062c3f280051816049e19f80a105fd01fe4cf807f18ae242c1ed40a1980e040203fc11500ee2a5c3c182ef00de29c43e6807f027205143f2812f18a501fe03b806f05de2a5c08a80a118b21e0c23a8a710f9a040c25b812d02d224740af87e9024e314c2ea807f0fca0074599412f896e01bc097412d896e1fa4120824513aa234c21c87e50656314a093c7cd123a100c2b2809b032608641f38641155a0492050c077152e1e0c028803b03de01dc54b81150fd21e0c48e806f05de29c43e6810302be06ec25b8b4b014204f40a281470fca02ec002890518ae302c19f8e1b05fe073c28740a180ee2a5c08a8783007601bc1778a710f9a040c23a8b4b024e32a4050868518ae302c03c40a1814205ac62b8c0b146a1e0c48e805106be314c032801d0c361672050c4b7092e315c24d8c0b014204b451a41ef86be354a0e7c6dd03d504b63f48241048a27542da8435081a1f94682812d013906ee3c181bb16b5049e08a8241048a08fc1218077152e1e0c177806f0916123c0e7807707060ddc08a8a970f0601bc53884b70f9a315c2b18126839f31644ea894108ea3b2c469857a824f1e0c53884b7024e2dd4629832b0fca00740578cfa837711d453884b716c50456177806f0376072426985e318ae2e82081c103022906ee03782ef0456314a0afc1a51cb5049e56b8a6f16de30640cf850e81fb30041db407780ee315c62c8c0b00f3316456184ac80ef01dc2f180790baa314a03ccba118ad01de0e4807903461e0c177891d00de134c03b85c502be1f9400281ba80ef1fa40378405081201dc3f2812701fa2f341cd8467096e2c9a0ddca07154d01fe6298e61073e12dc139407781360bbc0378d6900ee01fc10c87b31dc2314a0afc63305de01bc12082451282051468289d5097231fc3628b32828b02bc0af84a5028d03fe18e8635081101e607f8c5900f22f8462c8acb11ba132a07fc91d037603fc0a287e90772101a0a2c14505de01bc0f781cf09a6315c2f18ba083df315c1ed41bb921606ec3f4891d03de03fc037840706f60dcc2518ac118ad07be0dd834900f21e0c48e806f043a026c23b8819041606943d981ef000a1f9403b807f09762e242b9421d83760d243f4823f0486051403c8d15080e25e410e8ac118ad08763f488fd0b1218d42e28ca9043a1e0c177891d00de14ac105873111822bfc58082db18ae314c72c85e3173a32545e48af68947229c5e6420b88ee12c4392804b0582082a0ddc145037601bc17781cf18ae134c2f18ba084b7128c26441bb828a01e4177806f039208ec19e8c5709a6378c2f1891d158214ac12d81ba828b24742cf890b0289167e07f859f0fd20ee4203415b95121e0c177806f09d61eac3d9815b01aa0cba2cfc2ef00de08ac6294145828a0d242e285b10f060bbc48e806f0b3e026c32385f48b3f05141a4862f05de01bc62985d50b3d191e0d287b31ab200143f2807700fe12ec5c4832e8beb11dc2588725103233da2c4c0af13210d263f4878305de24740378405081226cc04d831709621f943d9816100ee12ec5c4832e8377315c10e8783123a250c46e8e070dde069443586d2828b0bbc037822b18a501e648e81bb151201e43c182ef00de156406c89790692104c20f83430b120512115c1cd0a750516362842f028906ee03c82210bea01e43c182ef123a01bc11581cf033e214c5ed8c57158206ec3f4834912f20d0c3988c1d16a20d7a0ddcc5715821e0c269823b0bc60cf40dd86570e621a5c51c8a3b0de108ae2fa80790f060bbc48e806f0d8a0d3c62b8c530c8e1fa41a483170fca08ac2e2862f0bde0d0c4088731190a34ac2f18c95194a128c2178b328c8f2b040e484d30476178c19e8b6f19de191c6424657958230741af8b7915de2d42323c731068517d603c82210c8e1a142398c5280f3242c03c40ff95121e0c177806f013613ac3d580ff02121ecc197407980f2315a1dcca8912f21562115c8d1080901e62fa807918b220e460584ac80f317d403c85f510720bbc037864718a624741a1809b0e6208ac398809b039211044f0859f067a178c6228e56845710142e2862f0bde167c40885e31cad01e61ed8a89107207243c182ef123a01bc672834301361cc462987fb0baa14ec27b8c450fd208ac1a4840512f217dc68289cd0772128c2648e6100f21f92323c91d00de13c42778343013630b40ec83f51c7d17d62fa83da8b3f00741a781c90462134c4b28c951a2a3294251842f1665100618e8635080114ae177852b10322e1c2f188790b3e134a2fac5f500de1a144cf81c90f060bbc629853b08e61fa41a48a8912f2271c5c245f598b22f845618ec4869324742b283490b8a1c4a2ebc0bb129d1746629897700a916464018b08826704cc5c8458d879a11fc71745879c522adc3b8456588122e042018c4b01362a5c48e86ec813b2e0404e84028a97308c126453f90a62dc2164c91d05911366321862f0c45122623d84811e16318c2e484d2890b211c7678e76882f314c1b38b4687df011461443d9923a))))) (q (q (q (ReplayFast.packedGroup 6 0x69e1b98c5701d22a4408a891d0efe1a9c0da88330f5a36b40d38c59113e2b5c10889148453316444f8ad7122a31cc0cf885315d108961ba837a8423214c4a241a78efe070439f891d0ca609846ff83cf113e2f8c2f389ed122a25ec1af8981034d07064cf839e81d31e0c0748c59113e315c1b9891d07aa24540cf88530a1d06d6629801d093105de037833d046d0146544803b00a221b2080c577127503a6448878301d21a1408040a7887e029a084caa10369040e43883230dee24d2080c10318a603a4544837303c2315c48e806f1c8a2aac1ba819f16d62d945b08c4d02120c8c22581770fde113c0808c53095215345fc8e310381040624681b50f8a040459b86950422203a080c91d1af21ed43e28101101e34bc1144211870e0c7a0e0c339013d05de62b8373123a00747228b6b16c20dd40cf8aab189a04241918d79151207842ea83c500de12d41718a571e0210fc296827f1666136c16d87e5024b0cac1544109878a135c26a8349111e1aec1b589108207314c0748c570ca607841e282611312007416e82bb0932058449a82c1072503a6074868701d2314c1e28c5706e601bc16d848d151220744cf8e45096e31340cf81e3003a0a6c3398103103a313425b899f00de119c6da4103958236d42258aa305462e7411884d312ca06d4092824504822ccc18789d50af503a66298c5706e6247403780e906061cc43bd801d133e040c2548225151202245c28ac1064609fc3a887f505b1040e629837301d21dec00e899f02de05dc1e28c5700de123435d8a89103a12dc5378c4d039207041088ac11b6a2a8c22582a3173a06d4769856f061e0a3c171843f1e020b2427b84d309b6040c0848d05080909fe03785d70b1a203c114c407120902261e2891d0ef600741818731044a055458982f1155631341148357011209fc3ea42f1860605545898635095200743bd891d0bae2074626822909be0d5c044833d0a22189a114c30305f200344bb816518c2312c39886eb15121bb2112c4a9123a00741e282610ca60f641e78225095200741e287d5186e25dc51f89e709d508960b08b85126a215c19181a684230f14130865307b211943e38add0b8a0e4a074c78318ae314c48e8373133e36d45cd8b9d158205840e48b8501d208a425483c500de2a2440e8e4506ea119c225819f06be25a41e0840d0ab208441f186eb070e1c0c40782f101760f4c3a687c50f5a200c73684ed044a0ddc60b8e0108660a2432e437798ae0e1c407874d10062e1419d8e0504f622344e987651b4508a662b8373086903a662983c518ae0dcc03782db091a1e0c544881d133e391425b8c4d14de067c0f1835f003a088c11482a3170a2e84551844b173a119c0da812501d211dc5ce84b7133e314c1e2806f0ade253c07482e3087e3c04057821109b60ddc02a447785c610fc780830f051e084427b84d309b634144d98100836b1f140da437786ee03fa233c3c50ca60ba45ae86a10bb51196130855288c3305442e445f90a6245222cc35f1229105e560841707b510e64cd89f71d9110d61ba8e451582105e0cf83b6881b06ac6364407835636ca1f7c17f030621c21ecc2e913150f4e07785d687831a1c23f83cd06a618e21dcce45033e0e7e3c1837517750e362878be11b9d0e0e44f8b4086f71e0c6378a850f6a1f141ec871f032634e2030d06d18ae416c2c28ebd17661e8c85d806086eb226c4298e4486e7224403b434986ce1a0c789432f9bb61d220afc4ed0b8a1162080cac1170a0c8c48e815f0da6040416485fb03260bfc27687670ccd056e6ed8ab313ae056a17acb850b9a2dc2105ceb316e60bcc10542db933e22aa139c8d90d8108fe1ba851c84572f843ed421d8dfe0cf41bf420b85560f4a0f7c025039f124404a84008377062c46641a99bfa161a0a3cf9d028d06965f282fe8347372c2bb416b989a20f455f41698352068c35f4161989a2064274415b8c3a10ea0aac4dd0e65051e3578092827331645748e84825f08fc662412d93ea3a1203bc99f00ed049e7668dc681f7143c6e7407780ee03ec096894100ee31340f082ef00de315c6c78b7518a6331c093412d989a213c5c38eb318ad03ee626884f123a2a242a786e7171a31f40ad87dd01f501fe03f8c4c824f00741aa8e94824b197c37c40e983560a2c32f83e680ff20640aa4077933e250403b816b0f0601dc54281150e7e049c1f38641155a04bc03b8a850f063b2c03782ef027204b408a873f024e0f9c3208aad039224740b082f514c601fc0928c5301d20c141f7814718ad049662b81a505de0e3461980bb024a05a20d2ccbb0e120a1c602412f92ea2e140978bef18d60bd41438a250e1105ae30b8c5682d32e7c3534161950a1e0c76580e9039229e419b830517120cbc5998c57028f174460c413980ee1e0c39f8127123a37844048bbb13d60d7c37e412d80ee2a143c18ecb0e7e049c0e482ef123a01bc0968139025a01dc54287831d9601bc177873f024e072448e814700fe105a0a3c5ad09aa1a0c54287831d9603a453c8337060a1984629413992ea2e140978bef00fe105a097cbf113de0cdc2e68e38825b01dc3c1873f024e24745dd88530df9049e48e86dd02b504560d281a307b101fe17780af173e12ec0b08e7480ef01dc1e483c1133e2d2a03bc91d0f0601dc54b807f0906) (q (ReplayFast.packedGroup 6 0x3812058c0b1088610ca0e9c04109220f1423e80591aed07062b58aa2835706343af419f98ae067a02dc97700b5067e1a68ebd10aa0f6a0bfc3c90d3d03ce44f856c80472a6c1ff402180460084079417d82fa05fc66c4187830a061c66c40138026062c62b419398b2227c110418b98b2302c03c4137878a18d428f85a90ac2192c173413599b60932098cf951ba219443a44109910e0c5c126408d906a0e32039c46103160cfa02ecc4d217601c42348ddb034e2ad2009c013189a3a840098c4d18a60234625805d00de267c1528c571b1e015625a85d505320db4614894f00e604dc0ee83851cf60152046c08d00263a84626408d802631345c3884f123620640d98caf03260f9c3228ba700ba22640e94035994a34143f2809908b61012009c05d04c2017462b8c4b1582314c0098aa300de12d40a0829907e9004e0098f9500ba00d475080d31f3a37dc34d868d18ae0d1410186af00163b8c3b1864f064a111c35580c71582314c551899f170a0d3444c8ba1033e0a8c7d58b9d1d7a3ecc0468ac1133e0a8c5c2819f0f1e25041a6821102120702046cfe7028e023462589010a2d02364a087ef07d23fe422290010eea404c0468ddb1f82275c0988cd9035638141848551182e04d20ffca87089507d66118264826b02ec0e5403580ba312c62980350282175403784b505320fd201acdf70d360174346899318961fe4696820300263e5462b8fab1a6e002c77187630c9e0c9422386ab1482382c5c2834d18a62b0444c8135133e2e8440e819f15463f9c1518e93173a39fc0698ebd04d6161c01a8ab31fda400c7688795011a240428b40d1937a0e22046d08f00de406c634846300e2305420b8bdb0f2208a2038d0bb10ea07d43d440359d9a1c32009cc4b18a6089401a8c4b0096314c02e806f0f1e0954160801308e60d5404684ef092201c45e040139bee1a6c02e80351d4239fc1fe82031132312c3c782c118ae0d3462980d100262a7c0ff86f50f3a3c8433440139d42034c00983eb1fce09ac847878f0582095480d834d15823fe422287731f5637f42c39001202631a42318b85033e01840d3c3c50922012c2db80ff00361cea068cc57189603440d3403598a6312c01a83531b2d00d602e8c4b18a600d4128826919ad094662580131bee1a6c02e868d13261fe4696820302a23eac80d8c531482382c62b834d1dc62b0444c806f211e094462b834d15822e842dc897516ea0ce473842519fce09ac7668b85133e2e841518aa3103a067c7498b9d1cfe034c75e870d1bfa161c85d8ab31fda400c768879518d2118c1288439182a105c5ed8ba50451094643a8dc884531d545368a6f03122a646b242038c9e0c946b941cb878a136c2194135933e2e145b38193150222ec62983e50e060fe41e5884f040604d45f54035839600d2108c91f17060efa068cc530f1e1bd4037834d04522f7c19b8c21067203446f58c5281a303dc06885d50421034607b82111be1025e2d984f101a2025c5db4229999239720d3cc530f1e012c12a8ea117be0b0411480f715362a843e281a7128222445608bf10fde203c401890511f623d44b985bb15ee2d6458442299bd6314a108cc53096e3334552420f803a1f1a0ffcc15069a22445608c4b00961fbc7508a9f03fe200c17f80051306083c5c785b10b6e067c1084225879a133a108c4ed17b60944367419f833e1e82107cc4d0f1e312c12a82c1041e1f9404c866883db29b429f8bda838718d46268ebd12da0b04281850d0fe2221a0dacc311895017662b805d036a207462641b59862312a0a6cc150eaa25340c4405d829a313448d8b95103205a4305805d18ae0f14329879b126a2bf44b4889d038620e40da41c38ca62e541cb8ee51e3106d649a81b4829b312c0e6805d034e314a02ec05d0baa314a07dc91b172a0f8202ec89118ae312c0378c53078a0844626891b172a206441a81690c1603ec41c84d509de13c41918103120a12d464c8bb50b8e077435482f9029a0cac2a0805d05fa0bbc184880f05fe070c1a140fb9122183c07d83c512da07b431042119862312a0f6c5c515fa28140f687b882071fbc44889410205082e17f83f31061081e64583b683a7313440c891b0c162e544cf884f0d7a0bd41058791103d04e6626891b103207b409c41b5995620bc1034139989a213c5c3881915b63a2a096c9e31c2102de6268e7d10fe02da08ac50f14dd00263c1800881d32c3458888ee819f17cc0e9400998ae002406787ef18a622440748a91022a0dcc1da812d1b5a31644cf8ea102720d246264139987e22445a483751c8a067c2be81c105460422067cc530272002444880e91522045462b8373169a02ec40780cf120904e644880e906e604b2067c71f06ea39140cf857d066e033a096c99f077100260748c57001204b472786851d0904b60748c5706e62474096813918a606d462b881d10ae313209cc0e918ae0dcc48e877f027200246298687036904e662c8139113e117a096cc59025a3a1444f89f308b1070619b8bee836b03a41b981c1044a36943bf41a785ba0b0400e8261057500260748c53034e080c62685d506e601bc0048da5044a12a40b28299100900260748c53034e2a4408a8c57123a06d441980091b59069e0748c5706e62474114837301d2314c0d38da5044a315c40e88571899) (ReplayFast.packedGroup 6 0x99c134816082af30c4134826701aa0ec4330815702b216bc2d389d482c3314c25a81530d522d1a079c06500563134079847318a503ce079802b00ca31344cf84c715123b2c0b08c5900560b8c152826704d2052a0b0c60f1862058400e8c5282c3224401584c7078e281c171802b03c2314c2ea8b8500da0ecc4678b3308520bfc1cd80050a5a015c261414b98a6175403683b30d5210a41cc40f3989a00ac2638065133e31641e2861f04d2099c15282e303c22a24765814b168e1aa4629407b80ce0762032cc570056069a02acc5906be03ca00dc1b30411004e62b8c5300aa2f846e78a031402058402a8be1158606bc022802b1d8a174c448817f156207044cf84d703c2019400985ad0582070c1a68ebd00f609d41fa8a9514f60c6c321864b0b3a0b5400d8195009a29544904161989a0ab4046405582c2313401581c1008a31640d7896d04ce09a44cf8c530fd62b043fe8ea100d601520b0c02b18b207044b6826704d216b43308c5280cb314c0e0802b02c22f846e780650315058601584d7035e011462c896d04ce09a40088160838300ac342818b18ad06be01581af18961e0c0e081e1044608942d185d518a5089662b822517c2373c0c5802b1896019462942258056088c62c896d04ce09a43548c5280cb280465b8064844700ac342818b18ad06be0d7802b0d12312c0b0802b111e314a0d7c02b06ce314a079c0f3035d04562d4863d09261a6203bcc4b0f06213c4e840519236227c5448051022a01dc2114153896a01b40a94221812a14f2108c3b3016a010a101c48b01fd077605a83b2838707842ea836b12a907062d58b8f0b5a089a0dac009002506be44f899f06be008c2e5855a834f1a140c5419f900e2934525416592f232fa09ac2470d8d049e0048012824b20a43f140a18142210a074c5d500da12d417482310a76238c02985da81bb312c3c185131512108c39886670e59034e21d8c230ce100ae0158c5681132e3436b88de80e3010423e402b903a00aa030c87f19d604d202ece7d042900ae62b802b189a067c62c8c5303920b7407c8ac10ca631340e080b9039500f654d8a7d14e100b67fc803c8057315c01582110f1e01c402e8ac1189a1fbc73f835900161a34771876318a6067c85d8c59211e3fe44cf8db507b60a8c1a2864f108e0774223802d170a267c6d685b912ea2a046f588b0805b00b46268165165a0d8c721402da036022401680d3036900ae0cf8c590d0e406c02e834d1582416c6268c5304221fbc4a08e7f06b2002c3468ee30ec622444c9908f1ff2267c0158db507b60a8c7f38fab1d260d1442a8445078a05f43278847011237dc10a8dcb1dd63424223815104d61dcc24a806118d2404c8008e291bfa049c3934089973a07fc5c2899f15822504448848d16962a6c4a68ed30ea20d7c11180e909d901c61088c4b00ba1fbc4a088911c8a312c3bb8ac10726267c5c28db5151222b40ff8d0705462e74401826d16060b24101405d989a072410887ef128239fc1ac800b0d1a3b8c3b1889118a6067c62c908f1ff20224160801b01ba406c09281af1fce069c22283c51f2a05f41a2864f108e1da40388df706ea391442a8fab0eda09ac3b981dd1a6e38a4800901318d2118c02e80d3038507766268d73186101c673f835900161a347718763189a067c62c808903920b040d781a71f2a084462983450c9e211c3b48e93112225043f783c502fa11147f3812501ba406c00d8993211e3fe410a8dcb1dd63424355826b0ee60d341ed8fab10aa34dc0e18e2901a640047ce90131f6631a46ed846300e106be06e821119921e3c4a08891133e378407b89eb1416284c5508a9b06be36744138eb3123e2dfc4a68c6517fe1bcc4778b0b16221a72092cc4d03920224629801d033e316414d8125078a18d4383822082fb05f4154412581ba0844015ccc90f1e2504448899f1502378407b89eb15422a6c1af8d9d104e142448f8b7f129a2fa46328bff11de20ac69c86d91c0a00ac52940dd989a0224629801d0422067c62c868702ca0a3c4cf8a8103ba31340b28c5907ae0b040e48635090605541fa871d0c4e355426f82cb012a155406e841b009a102c0d7827e8113084415d8c4d1896067c62c821118a6094416c8a890c6a0f144a088911c8a21541ba81c901120a1415e8289044a37fc4b686430a1a01b409284891981022662c8c4d03922504448801d04aa0554036866501120da417d8cff01b10b660cf821118b21a1c15dcc4b0f1e25044cf8b2715422a6c56081ff05461f2c76942a9830e33641328e050aa2110c60b8bac851f316431a83c5189a0724160801b02ca055424183f511aa25b46aa87f10a0233c213fc50b0a023c7a0eeca8119922504448891d085e0dd439f87f510aa0d7c19b857d12c614bc0ee425589520d4c6804251989610bc42a894106ea24743c78891199239d419b8a85183a0d7c2be87d914f2258c48287af101d00f6268803d200108a67fc84450ee500f601e8748844b19ec27b4221896a01b462681530fca134c2f18ba08423315c0cf8c59078a314c00e84b500da0b8c5998891189a049656082e3039212d4036899f1b6a0f6c551837f1216134c19e87e50fd204920fac30f13a9071e71087f31c3d056e7718ab31bb6056c21d818303e904be0e3812e840725a41af41dd9c02))) (q (q (ReplayFast.packedGroup 6 0x1ca019c3351a59007600e80350066003c42b8192806700740078193090600cc4d485cf18a500ce01a801d0066315c007819318a601b43438193079a120c1a688911582035c33b82a30bc62e741ed836f03fe21545d2835f17b6053454c86b68087232c51440358066313442783db18ad00ce00e800f00661a0c0c94033803a003c62983670a2e31d200ec01d001e015401981cd003a0ba40078c57070631640598c5316d203340a089250a5a1aa474b85b308de0c2c17e849d0132012c4cf88ab08ea17540e68a811516010c2d186790cde011401a405598a6315c1ed885310aa0fa46d2404b8f1e03c40564045894e066406481b0808707f40fc8122803b314c019800f00da007462b899f170a22440ff8ba107b60dbc56085e317362e7442a8ccf06be053454c81ec803b314c0078c75006607342ea814118ae0dbc4cf82db069a2e9423a8a8b0d8a3c0421f801d095613bc1b283d1061500ce626891b1032213c38289ab001e182c0228c4d1236012c40c860b001e315c1b7889d05d2213c362870518a617540c980b300da249435484ff00660fa45ed8ba500861a8a025cc4d1236206442787051356267c30581ff001e2244629806d008a175462b8ac1069a0dbc60a82070b962f6c5d287550d46078448a8a991ace18a2022c91b109e2244362899f172a07fc72382f5055627ec3c88bd50d462454238882701362a6426089b11ace2f9c2f64043896e0522019c06d0baa0784194402b846e134c19e82ef115100a603681e506d63a8a00ec6851c85004e0af8b04802306f435f400f803a004c40c801117c2246c44f8c57001e20e40158ec5011a186c1808096803b00cc0098029036a003c41c801117c2315c079802b1d8a028400e8c528067315c0088013101a003c01584d5008a246c44f88390b82280c500850f166220f44378301184a0bbc1ce80b50766314a014c02b0b32003a009c01318ae062a009cc4d00260044007802b0c361a146184013989624740088be118ae373c5018a0110ca0044007802b17c2312c0f0868509de13c462684c7113e0b8c616827700260844629401380aa315a008c0111d42003c0158c590026314c00ec4ef09e230b417181e10baa0d541d984b500da02bc05a85b3005210fc74e401380223a8462c801118ae003c01584d51d1e33940938ea901ba13bc27882e307e2003428d8c5309e213bc1f88067078a16f467281e10baa0dac751810b021e04340828e090c0210fc019401198b200440098c53005631340f082c10182012c697800f09de13c42de8ce50baa0d540128c6107be09a40488a9508da087c5e6401398a63164007802b09aa004c1e285c50022019462684c718ae13bc2788ce5107200745c2846500863b1c134810280270194015800f18b2315c26a83928023314c6268013001e00ac62c84ef09e216f46728011001a390a009cc5900ca3134007802b106e315c26380130b8a2fc46838c53001e00ac26a84c7078a20e40f085d500f1004e26a801318ad01960158c4d001e316427784f105c630b4032821118a5019662c8c4d001e00ac2778ce500ca390c2cd8a2e80cb003c0158595001e00ac62c84d500ca2fc468385c5078a313426381e118ae20e403ccc4b15120f1c48e8891170a267c1918f01119e200c17f890516060c24387897909b62e2a032cc4b001e00ac62c84d5189a0f1c263801318ad015626a801398962a245c288a1133e233a007c00f18ae01940da8055011a174c211400f801e019462c83c511220154009802b18a6007403c85c50c1e188c14a826704d23a8425a814a80f3315c5ca8819123617bc57e896f120a213c0d9405187860092007cc59078a003c2e2862318a600ac263805100aa01946af8156801f015462b801300ca31641e281b50056131c2118b9500a220d440c8afd12f225a417d8c530606316400e86030022003c7214051819e2f8444f8013027200ac03c80cf00aa0194009899f00a211cc629405197c2312c3c18819172a1b9c3158a8900a2233c56a857101f6082a09ccacb027103ee1008caa81e7312c3c180dd172a1b9c3158bcb10e221240dc80fa819f01946258c59078a033c07981610c1e0a94133826902b10586079805518ae20d44488c4b1032246c00986b10e622e1c0b58ac50271056602a884f195e1bac62986131d5903ce03280cf005611cc62940cf989600243c1805501ba2e54373862b133e2a2444d884913d2233c17f819d18ad028648d8d9d109a023203cc07900561534629407980f20074629407980f2019412a8c5280f301540328c57036a20d406e405598ae033c0508c4d18a605846948a01140601e460180f303fe2b0c5f0802b098e0194009815904be09743548055165a0e4a0b0c0f304c2314c0acc0f30056131c0328013041e2e147638ae081e700ac263801317c2373c5008a030fde0d341af87c90719033e62c8065019e0f1459740cf98b23134067802b03c2019417180d51862099c1348160819f314c62580a1085e0194009802b189a131c7638c59078a0b8c52b894111222b041c98b65019d02860328c4d005602842398c52814300ac0f0806503160b8c62680a101aa30c4133826902c10286079802b189a267c2638c4b1512314c5f08013003a2e141d88181119e0282079c02b03c2019462682e301e6312c06a8c591862) (ReplayFast.packedGroup 6 0x70c847801d18ae0604749858504ce09a40ce901b00e23e5444c906d088a3f9c0d4801b021e21744078cd90ea21d5c714815f126d04de0e0888117421aa42ea813682071d5c20e8103108107b61c3894d007a29f451b896912b5057e7fc877512d218544a58df718d2049c231820d0f463e7406e8fb30822376c0af410f913218d41e282ef19f2321c47582c5067a39cc640806b049e043c1fa41e9803a22045cd8c1700360c1c3a688f910362aa40dc8c97190e0cf45f3803119020b140b081e585fa092c0fa41d9824e36446fb89930145074600e888118ae2e6c60b801b05de33e464388eb058a17b4163833d17ce32040b0825703e907362c28fe7003a06a40cb88471dc61a340058f0d1bba111c7ca86ab04d6099c134819d20362264222801b060e1d3447c881b1552093464b893f162236442ba820d1cfa2af40a38f9d1bee1dd410a8dc71a9237447f68dcd18d2118c3d180dd0822033c32490871bda2c7c7fe87411ff2367c29c87651b89070e35481378b46169409b41c183c2358a0dcc8f9103606de2f68c86836b19cc31985d883673b3476b41b1849e3c0c26d41af85ca12ca0bccd9f0e8101c6134826700e1040e3c4817917b638340608b9881af3fe4081405d8eae300406b8df700b904261e284911ad2006400f8108827303747f68139082106a61ac89071cf9069e3e287cd11e1049e09383fc833b25dc5964199a11e1922014c4e3190a196401441958e32188406f80db1871064e5608a9f133e0f6c1b78aaf10961e240c8c6a3029621445ed418b8c6a38620c0c1e103c63aca037c8c9005201bc48288eb067a2a4c2c0872882ff1de4593416b861a0bf20b0c93f128e31920afc449019d0496566875a822b195406841118d52223a083cdc70a9623fa06bc789018228b453040d181ae049205acd4f0b0a0452014ca371cd1006e00e80d505c6241c626802918ae006c5c68a81133e02d43428eb30666138416680d0816b00744838c4d0052315c00d80d51502267c17180b509c20b345e88899021a2e3440c8bf1158222f4405892a81a32b0445e880b071102d600e8907189a315c4cf8b8d03c2078c759405f97e22b044e288bd1b36034200dcc53003a035417183b3016a315c0148907189a006c342815909c20b340b0801d120e314c17180d5189a315c1d980b5001a006c342815909c233b4083811100be11f402c849d0632057a0b0c81917e22e1c560880b0e6a2114638415f8c6a35120accb1306622dd45608d6280370074629800d01aa0b8c1d980b518ae00a44838c4d02ae11f40128001066220645f88b8715822dd457e89790322358c5bb84e119120b3400d415783b6099c5e8414b971a267c284401b989a1cd432c801a8287285c685401b989a20645f88ac1170e006a082cdfd1f3a08a47d984951bb61e8c0168104821b23dc6d5409381ba2c7c0864029803a241c17180d5012613140f0868509c22524166889904d200a46298c5715ae3134271881917c2327c75e878b1406280418087eb18e100a6049801d01aa0b8c2628685129209a40f084e10052314a085cb6b16ca1bc2014c6a900da1754162868503c20b8c06a8ced09ee12d40858029178216cc19885a301320e940a18d8c82270dbc32c8112802306dc0084113972a324c62486df1081024e00e8907189a052c0498be115962b6c00e8907189a2e1c17180d5022613842f8885110963af462b409381263694629413b990a24da089cacb170e078c4b84093803a241c0a5905b211e3f9c70589571cfa04ec32782e301aa29047868ee3108e208c3468ddd18ae1614629844519da0ecc049801d01aa0b8c1d980b5096a01b45608907189a2e1c0f18d631626178c198839913521422049c4e1020e044c7668df71dae19b471a8d4907d63e7c13586af01261dd40ab868720362acc24a8fed1b9a31a407980dd07ee033c32490871a9e41b20abc2e3016a16148478bd104ce0e8c80d849502ae099c2228fe7129637347fc8fed083e374421b805082af31a407980dd0822033c32490871a9e41b20a6c2cd189a2e1c40c8c93036630545608b8710320e3c1b786df120a30ec6cd83430eaa1cbc5a7414b803a241c6268c5702960f1431a870705c6035456b8c5300da12d44cf8b8d1946293c2f18e2682970f1431a870705c6035402f8c57029a314c0a982fd029505361e282e301aa18d40ed81df07e2005418a89df1702106c1d98c52829710fc2f18ba0822b1e8c08a410d9bda043207dc06501f50526006846f03dd050617b87e1099904e66a880ce824f2a746c84125819e1042091c491080100ce09d8a9d0065047e3b9849512961e8c6348db8822b0374086d087021a1042087c3151701041606e8c69020a1042086c649019d03ee06e894b01f60fda082cbf5019d040e4a580fb9a6a033a079cbb30f49002e005876281d3002c3b040dda1761ec206bd0bb0e8d033e85d8744819329b41418a6e8183026c34b40b38dce047a053c0e7014d02be60f8c4e80a3139c028408990a20222056c0e9189d004e2ef8012806f13cc17d402b806e00aa013c02718b1028644b822a81330f1426c409787922852048c675022902361b581e880f32054092405580aa0eaa039c351078501060e88356801b003402040658352314a02ac3fd0899012e1ca80a8808b0cf41194035982a)) (q (ReplayFast.packedGroup 6 0x211c6ee86ab04d61dcc24a87a301ba0fdc0678649210e353c6348047129501661278baa80a3014400c868518ae2e82023cf95028e38d47668ed6805718d41e281d309220c7403183ad008e03fc127802b010a17240b882e68063178c1e286350e0e006c183874d11f22aa440d8c97067a39cc640803100d6093c17e8b8100b2092c124831505f229441104051803a00643428c5718a6052c428899f171a06a4771868d00163c342a385e3003e3e5429b8e931f562e6c698906d0d0e406c84786730cfa32e400d81f30132138c2228fe70b0a20640c982591ff207b4030801b18ae138c00e8c5300321a1c4cf85470bc6007c5cd81f304b207b434281931ff220642c2814b10a22e340c081a91dc61a340058f0d1f2a14dc7498fab1a620f1431a8707182e41b480d908f0ce619f404c84451fce0c1c3a6824d1b22193c4238ddd02a209ac3b980d11b3625a40288b0916722c4447481610f8600f2068c01b0e9a0c1c2f183c50c6a1c1c60b8aa903d2325c19e80df01b608e4018824f05fa2e0402c895e80c303446cd89690c2a37dc093864f108e37740a8826b0ee601445848b391006375437288b1139629f441681bd00c103462f18547182e315c00d80d116222fda068cff91032315c2c2801d030206a4771868d00163c347ca85371d26151c836908f078a11147f3801b01a21d4467c893702fa25a430a876d1bee09ac09387730c9e211c6ee8d371c52252c63484630f4603741fb80cf0c92421c6f68b1f1ffa3fb46ed8fb31f3a38d47668ed681a30f1431a8707182e006c00e8c97101e23ac739833d00c601ac640824f170225e418a852316121b245f382f90b7a0584165888103c901860b080a880a32f9c7668ed71c6a051c7ce894b1f6631a423187a301ba0fdc0678649210e37b458f8ffd1fda001c6ed401f878a073c0e9849101fe018c1d6840f082a0e6a00cc01d18ae2b0400c8051021e00641e2906d003a06a47668197108e3b8c346800b1e1a37742238c531fce05441358c571d263eac5c38ac11032183c5828b1116722cdc30f8c170c4e161482d801d1e1a06a40cb88471bba006c0f984e304b21a3c51b806118ae183c5fe8979170e138c00d801d18ee26fc00f82fb0cb21f24649874d0e32343c0ed85bc80c33e540f788951a1a366c32c88c90dbe07643e48c931dae1d3438c8e351a1e22a407181e1039224fc0b087cd2036423c4d5882d1b8a29cc45b8105143e085a028c1c105c62f4200fc3030ea22c4c6874019821e2e1c40c8c571582006c62981f309c60f1444c826704d206fc06a801d18a6043c62b8ac11d9a09a4133805101a2070483685f90c96305c7f381a9032e211c771868d00163c346ee84471f2a1aac1358b870646067480d88991032161482d809909c60f14222801b1102006435485d50b46007c4cf842708560dbc0818a3710a239aa00fcff90ee612543d1801f003a22041e2801b0e9a23e440d8aa9192e321c19e82cd058a32041a1824f02ba026c5288404803f3a4c836826704d2067480d8f950b0a416c2228fe7003e3e541e281391f2a110c03082651b22376c1068f9d1f563eca09ccb8112f22c0c737880319b233ac6ed8d911f5604e200fcfed1ffa2c7c8309073210604548438d4f18d2252c0e18fab1a6d006683685f90c96267c80d889918ae161427183c5088a00740d4801b0daa21440818ff90ee612543d1815f1d4e006400f8ceb1856217c26d890514a23b0c1a141bf80a2067431185c50d1e0d1c4cf8259195628dc4bc8b37167207bc0e081b701be32fc36a86590ea207d440186e503a2203c1b8893f02c206fc4168a9b14e907d647c872f06e106de12c899f170e07cc0dc88030dca00a40e88751036d07ce4a38aa103e506de0db880e83df09644cf8b87173a2c345888aa910061b94014875111d6074647a8387105a272209cc20d1331034683685f9182e3f9c00e81a9032e211c771868d00163c346ee84471f2a1aac1358c57170e2b041918259133e099c134819d2036226440c858520b6138c1e2844500362e745cd8fab1d2634dc068906d0bf23f9c00e81a9032e211c771868d00163c346ee84471f2a1aac13582691032315c2c283c5088a07840f181c91626423c0ec8abd1cfa066c1068df7197a051c7ce82150eea371c24a8d490f46374409c40d1838607443ba80f101be0a442de849500021e8c0f78ff9129631a46a7908701a219248478cbf03da00f44bc8b0305a22c440b088ee83a3315c7498fab17362e7483685f9003a09644cf826704d2067480d8f951132161427183c5088a3f9c0d4801b03a2178c2fc8c1711320f1400d881b155207a4739819b00d60fd20e8c1d1182e267c271875706de040c19f8a3710a232820e8cff90ee612543d1894b18d2353c84380d10c921954847908316ca41cc0ec81ed20c208340e88b1f1f3a05f46df41ef982e267c2718757020601be0b7885100dd070e0a38e29041a008465e8d9082bf11147f3908f01ba10440678649210e353c634894b028e08347498d90826f2c44554410f81aa0074629896d18ae2b041338269026e0074629896d00e23e5478681a91d9a065c4238ddd1f5634dc12c8c5715823f9c771868d0016111c355826b133e2e341338269033a0f1431a87070a8e192c60b889909c6006c2f18b9d1736060444081e903da) (ReplayFast.packedGroup 6 0x161482d801b03e6000c41c83c5088a011c02c8775041a12547ce87a31f66037420880cf0c92421c6a78c69129637347fc8fed182a004c6ed88510f3e09940e68b7680573eac00e8f0d03523b340cb88471bba314c025905b1fce1a34771800b088e0544135805d1f2a34dc65c826704d2067480d889918ae2e1c0018839064616141e2844500360fd4589830100d6004c7fc8773092a007c2cd85d5011a41b463387a30056206c748817d1d263644714820d12963e746348fb31a9e376c8438fed19a6045200fc585211e3c347668197108e377469b8e93008e32e4222894b18d203cc06e8411019e19248438d4f20d9004e12c899f170e0c8c40c81f309c62a7c3ab8c1506de2f6c420833f146e1d2c53980c105fe28b453e80130dca2cdc59c8dd50abe07440b0801e80bb007465c826704d2067480d8899170e315c2c2800310720f142228fe70352006c0068491004a042427385b300020cc4188861920da423c04d805d09c628dc4cf841317aa30ec32c883b0c7e2dda02ecff90ee612543d180dd0822033c32490871a9e31a44a58065041a3a4c6c8404b8006007462984df09ba05244cf8e9303521a34771800b1e1a3e5429b8b8d0b7a0f1431a870709aa423c8368fab0036315c2228fe70b0a14345c08443088209346c8864f108e37740a88d3704d6012c343867d0ce6064c0c0901b1ff222043b983bd1c52252c63484630f4603741fb80cf0c92421c6f68b1f1ffa3fb46ed8fb31f3a06cc71a404b803a314c00184df09ba0f1431a87070a1a2e042218441087a140c27e804b0b7a2b740ca864b08360b144ae8379049e17241dd8b13087e0bf202ccd91049a0b8c0a940519f561db40a881871bba32f44238d910c9d00de0a58851133e2a7c0c88789006d012e001801d18a6137c26e814903521a34771800b1e1a3e5429b8fab18ae3f9c00d826916263b340cb88471bba05441358f0d1d9a065c4238ddd1972137c134819d203613741fa8899133e3a4c2de83c50c6a1c1c26a908f20da138c77184451fce143412c8b81088609346c8820d00ca3e743ba8fb300963efc7e0879f04ca276c40d80190371012e2c283010d1a376c7f68dcd18d2118c3d180dd0822033c32490871bda2c7c7fe87411ff2367c54f8bdb1082017432640478386061c714402b878a0bbc6438231022e0474487401997ce0582001c01d00060984648802b0ad200ac62b8019170e00740018261192220645f08e8115823b7c5868be1170e25fc4b488511096228c018ccad146100ae62b801d000609846488ba118ae000c00e826116fa324400d85e3170e1a1c629867d04c20f1432981b505ba267c0c9818104f22ec200cc01d00060984648865318ae151c56b80190006194c2a3826101861a1c339867d18ae178c00e82611922314c1e286350e0e2b5c16e801b171a267c4bf818110a2212c13c850f149a1c6c4ca853d14fa236c04d884b10a2143c196899f17362e7456b8897199625341318dbd17b21964493893f0282220c4b0868100960bfa00cc99f1945000e62b801b09c6006456b8c0b112e011c00c801d18a6315c56b84e3171a267c0c0805118ae2e3400c8c53133e0604196801b03e6225c6058ad709c60f142f18b9b00061a14343867d0ce618240a58cad10a22f5c38d8bd914fa25340b0880f11de02ec3a88757164a10cc17d87010a32093c4d689b71c0a05dc1ca80aa8007315c271801915ae314c00e8b8d133e178c0018b9b03020cb400d81f30c6a225c60583c500b215340488b650062007404884d70bc6267c0c08635112e302c1e2801b04ce09a430683f50b7a1aa40d7830100d6023436188810b4a01f4287802a806318b43e88bd10c960bbc0188061140225845eb871b1c0a2f6453e83950ace31944a680a880c3315c44b8c0b10ba2e344cf8181065a006c0f984e3146e008c4a6880f11de1d4417d88c9011205dc3e28a8b049e29b404b8bbf06e1016662b84e300322b5c6298b8d133e2e6c0c0832d003607cc44b8c0b12fe32b44288bd717b2016400e8733165a0da41fa82e080b31c6c53e8663129a058440788ef0ea22c9417d85191c0a0e5400f405196f62de442886850a1e014400e86850c62175404884d7030218d444b8c0b078a006c13382690c1a0fd42de86a9035e01ac04686c3110216940158bcc80a30b8c5e8404790322e1c76f8ebd0f1a269c42886d716f604dc568402b833e01341738309046225e417789cb1036168200fc5670151000e62b8181112e302c1e2801b00e2048c0e781d3003e026c00187d106c2098c33e8673195a2abc015896119f2381200ccc5700321a145d08c57173600746298051170e00643428ac11d26161482d86872036423c339867d1972006c0f981a91dc61a3400584e3078a11147f38f0d133e052c191819304b206044288ff9008e20642e2868f160a28dc6cd82fb16722c44586803d0ea20584473404789f641b460b8047075e3eac2228fe7003a06a4786810920da36443278823108e1db46ee826b0ee612543d180dd07ee033c32490871a9e31a44a580651c6a3b3476b40479f2a07b429b804704b2267c62b8b9b170e2064560801b03e61d3402c8d9b12d22ff458182d111722c443f088e90da224fc0b08293053e256a02cc01b0e9a0f145548c97067a2c44640805909d9011e7488d910c9e)))) (q (q (q (ReplayFast.packedGroup 6 0x30e44b64007801a001a00fcc570006007c01280030036332462b84e3003e2b6464289eb12c6314c00c82ff0e9a0082012c81303062b645f88b8712d61642010cad913d6138c6648c8510322fc45c3896b18422c2458a8b0f16360704687401f98ae000c00d8cc9003e138c6428a8100bd007e62980190006006c6648c5718760c0400f80db187225b200fcc530032000c00d8cc918ae30ec18080068033000c62b801b003a099c03880170026006400085bc80332a045c682691132138c6648c85002600044f58ad912ce046c4b08b13138e241400c8a811036321c166871710c62ddc5928b211551006617f8829021a0b344338b4316422dda00bca81171a138c6648c85118e00a2009ca81171a09a444c84e31992321432c8c3b11920c0432d823d07ea30e44bc89051c96004c17f8829034e337c5068a0f06e1004e3a6881b137a1ecc0a14007878a062c56e84910c6a0f1404a8379083633a2001cc57003a0f14001883900260b7413086531922023c003861117a2078c0ef8b13186e00046b58819170e070458287a116222c3445187230061001e00e80070d0e000c33e8c57078a004c1308c91003620e416e865318a606d40a5819315460ccc13c8bb0800f006c00e8c570006004c00b88390ca60f141308935170e20645828b3905ba32440478c5302ae067480d8bd1038241b45ce81c91cfa06a4766819703c6154c31782eb1d26161482d8fab036a423c2228fe71e1a09640ec8abd000e0a3473b8ed71bee1db46ee821504d600647ca8d371c521dd424a87a301ba10440678649210e353c6348dcd1fda376c7d98f9d02023a94615821b01aa12d405c8b22803305646294017878a20e416e865304c232440478c53036a18d426f84dd1bde2b743838c39162616f433e806b11020ae40a5899f1096328c2f1827909a60e141188b8112f213e42808037016210cc02b82fd04e22544029863b12ba294412d4015970e32b464f4013803a315c00980030c22186c5c6899f03020b8c5e840138006004c30085fd002a078400e82e317a10056629804b002618bc5c38003107220642e28b050bfa17dc00b868f0c02416c7d5908f002a3a4c7ca906d003e3fe406a8018803f0354012401998ae006c00e87190582044c0a68895066606da00bc5e1035d005662b804b003a314c749908f1fce06a40098ecd032e211c3468ee300163c346ee844702a209ac5c38003107220642e28b05167e0d1c34785f70bfa1804191858520b63eac1e28445003637ac3e789af0342406c65e8d911dae38d40328775092a005459c8b3709c628dc12c899f03e62a7c3ab8c151c1a2f6c50f88510f9217ac47c87e116221b2c02e40159ff2252c63480f301ba10440678649210e353c8364013803a314c0258259133e315c5c3800310720c8c40c905b1f56006c0f981a90d1a3b8c00584e3078a3f9c7868013003e3e5429b8021002a000400b80cb09de066c51b906d211e32f47498d9100a209ac015868719460a8c0f68937007a1d4444a81ef101e0064582402b803a3c340d4864f108e37741e28b8118ae16142228fe70bb2067420e901b1ff21dcc24a87a301ba00ac0328e351d9a3b5a010c01d002600840f0868505c62f42010c01f1f2a314c0258259133e2e1c40c8c570b0a006c0f984e3000620e41e2908f1d26011c343867d0ce6064c3038ca3054606040f68ff920da008407882970b7a00f40458c81049e2e04219897901762c0c1688b0d16220172010d01b003a0f140d4801b1e1a00846ee88470c9e049c02c8df7148605fa010c01d03521a34771800b1e1a14dc82d8fab088a3f9c0a88d3704d6047c7f3801d03523c340328e291c6a008402c8ecd1dad011e009804b18ae0f142ec8c1700c23fe41a5841d170225e45fe80d50036315c271836f146e1d5c00e871906f2044c589889517aa011c5e84061878a004c83685d90c86192c0258e93211e007c7ca905b1f560354012405d82c223a2023c8c5192d009600e81a90d1a3b8c0058f0d0a6e315c2c284451fce1c6476682c5057e065c1de88470eda37741358d370ee638a44a584210f46037420880cf0c92421c6a78c6908ae406c7fe8fed1bb63ecc7ce8e351dae076419982e0803f00746298c570096161482d8fab000611147f381a900363c346f581092036007c2778ecd211e065c74988471b2237744118ed702a238d413580650eea12540c98ff90049007e0098c5300060f1402384f1003e0122023c01d18a637ac80d8109075e012c62b858520b63eac00d84451fce06a4786908f1d2636440c9864f10463fe4423876d1bba09ac3b98495004900ae2ec8411083a035a012c4451fce3b348368ed70f4638d407d401f892216f40128555012a106c2024013803a314c62b804b000620e482d8fab03521a34771800b078a11147f3801b1e1a226465c826704d20674766901b032e211c6ee844702a209ac02e8f950056037c148829d0b7a16cc000801f133e2e1c19184e30eae30540378012803f3fe43b98495003d00ae6298fab0096416c00e8f0d03523b340cb88471bba3f9c3468ee30016111c0a8826b00ba000c1e2802b019613bc0cd8b8120da110c749908f1f56007478681a91d9a065c4238ddd1f2a34dc7f3868d1dc6002c223815104d632e41338c5304d2067480d8899009609645c3881918ae) (ReplayFast.packedGroup 6 0x1346278049133e02aa024cc4f0016312c544804d18a2003c1e2879b0ca6012434281e10b8a2b2429280ad18ae0b347638873114102ae54488ab08ea03c43428938807b312c37181ad06b900ee44b8c4b151229c453788cf096e2f145e38a29086223e40a7402597c227e46008b97004a1efa011cc4d0cb22742005c00b18a22f8444b804d0156313c0f085d50d0a312c0048a89170a267c01d807f078a02e42cb86351e2a305c62b836b1462030444b8be1146228044cf8b851596312c54487791d8e008c0f9803d189604a45c28897059a33d449482b70b160bbc42e881b1c0a25bc508827b0d1500f64398803016e33e419f803d05fd0306023843f05623c0467e84db059a34740108234817331440058897009a02ac62781e10d0a312c5448949056203c41668c57119e1a4478c40b7970a2174702803d8bca25bc701400b98a202ac0268685001200f47f38ee31bea1a6c346800b1f2a3c3429b8c4f1d26049c32784851bba1aac13581e10baa406c6258b85016e166c7fc896d0c1e111462b906d20b63b343b9858515823b5c24a83ef1c6a1e8c7ce8147129631a46a79087022a01d48308d1f087e22fc6ed8fab1f6500f66258a8918a202e4026800901561a1462781e1170a030462886851896313c1e2854518ae2b04191899f03c22a240bf87791d8e00f45508905018613c42778ee68187312c1cb860f182e21c4439874d059a24a449982b70abe325c45a8caa8183011c4a482e3056203ac787852c8173313403f892d0dce023a05bc753129102d616d800e815731446258009189e0b6c00740a9892a3fb400d808918d1028e626865901290026026868318a2313c004800f1b25025e26d83a68013313c026868318a2312c6c98c5700122b041a6818d01f9024e1af842e809b3144625804d189a24b43738a89011e01fe62686e7125a01fc06c8658811f312c398852880b3312c373892d0ffe0a8407883b0809b023c62781c9009a3fe4786908f18a2312c62b8ac100b2024c0478c4f03920b82049c071133e15a46a98e7f05462e74027865305ba03345ae80b90395013e2228fe71f2a37d434d8c4f1d26049c32780e90a6e264c10a8dcb0cd63774355826b0ee63eac62b8ac11546406c62581290b0a41b40e48ee31c6a225c6058f9d028e3ecc4a58c6908c61e8c0278c4b02fe2a6c4a6806d0f960622027ce0b00da0b8c21f8f0102b6134c68f82471bda1b1c02788bf08a21cdc0698d9e80b3315c560906d011e313c0e4804d078a3fe4786908f18a2312c02c808f189e07241704059a0362a244cf8aa307b63eac02c8ac1189e2a8c6258a89203607247fc8535012639fc04b82dd0ad6164a02cc4b500da10fc7808121012e39fc2718c5d02761cc43be8058812f11147f38f951bea1a6c6278e93024e193c0748537132608546e5866b1bba1aac13587730b0a072471a8f9d028e3ecc4a58c6908c61e8c06e83f7019e19248438ded1a3e376c03682e3087e134c09a88be811b31f430e40318d0e0b8c17082b500623132026cc51014201346288c4b012e313c0478c511896013404640979512267c60084750f020bd204ac0a31899023634382e305c203bc0e489e500fd01366278c4b009a023404781e305c1023602e87530931013604781e318a2312c1708a89133e300423a87810b9a0134626808718ba04ea026cfe7011e3c347ca8ee31bea1a6c628868d001614dc62582e11802267c54484750f023a4c093864f090a3774355826b05c601b42e68aa3087e1d4c28280c509a60abc0b1901b211e264c0fd8637009a091c7668e7f1dae085471a8dc71f3a051c6a480851ba23fb40448c6908c6315c83686c7011a3eac45f81788127312c373851501b21cc432c408f98a2023c0078c4e8123003c627408f970a023c42a88531896314462b8ac101f9023e4cf8eb318ad023658f8ded0f4e03741fb80cf0c92421c3ac4089888a3732042c4450ee9020e5488acd159e0bec4ce858e80fb28cc5158a7280ef31a43ba84630f46024a03acc5720da16144e1407195961b9c544897f133e036401d865880df2a244cf89c680d322cc4ff86b2803339f46fa8c4b016e006200fc4a1003d018e60d838480c3267c5c6807480bf312c626892300ed017654f817e80b3312c544814b0dce21a4376405784062752018cb8d006100de342803680a33164023842d084a30e4311404da012402c22a811908ba08c42f080ae809711f4023c2e301ce077201bc4d50c6100c64cf8a4e805703ac0344029832e03a2012c17302de1e0433f402192f2026c50d8402803f11ec23c401d81de163200dcc5720da02d200cc61d0cd9005e3eb82188007000c62c8c5715ae2f84762401385c63bea006c9030a75001e62c89f915ae020a001c01d0006241c6264003933e2e3462b84e3003a001c1308c9105ba000c00d818117a21a1c00640078006315c0098533000d004e62b800300360074560881917e22e1c0928cc90052150c39e8a5f0026078434281c4802733242718ac10275001e0018c53000e078434284d5045e267c5c68a81002600044b389c7009a00641fa896c8027314c003801b18ae000c34281e1045e005c26a801312d9006606f836b18cd001e62b84e30006006c003868719923214006c14b10a234ea003cc530006315c00d8019003e005c006800701b6)) (q (ReplayFast.packedGroup 6 0x22645c2802318ae0cfc1b78ac1009a24140218c1518a2312c3bc8ec70eae0082021cc9713ca1792011c155126100066288c4b1512010c000800d001201ac6258a891e1a31441308df50d363b340cb88471bba3e547f38c4f1d26049c1068147016e00a429b86ab04d602147ce868d1dc6423c4c9801f203631a403a84631b0235246e382151cfe008a021cc4d0dce24b4047807e8047312c4cf8c5f171a314449686e718ae423c00488990086006c3c0905b01562bec503401f989e072417184f7096a01b41e2826704d2240407785cf003e0b5c24080af02da18bc32184411bbe31fc19583310fca016c11d82fd017e02f42834001801a0024035826704d2267c25a8c4b1512313c03682e3078a31443068c7f00020034004806b133e3fe41308f0d211e31446258c5715ae0a8c0118c5715ae313c0e483c5096a183463f82e309ee01b448080ef0b9e007c16b8481015e05b46ef832b0fca2a8c269402380e215a473f8b9d009d000662680870dce24b4047802302ea00045718c2d1626328c29385e3087e15ec029805b137230a203ac0b71fce3fb47fc8ffd088a1d64836807680df37d462582150832023473f406b98b2002444c8c5117c2299462b40619f2a3364395403198b22b2c004889918a22f8426589d8801b00c40068060804731446258087189a24b470b802280c3312c628803b9512300403f4031816a00241338269197200c426a8111189d00c605a800d0012099c13486a9189e17545c28c511896300454480b9006216cc62b806b108231240f88c57182a2db40858339145625641cc403198960024134826719721aa40eb8c4f0baa2e1405c80a918a2300433080a10b9a16bc04c8031189600241348267017231441308c010ef23b1c3ab8c57182a21041918020806310fc78082e300da14b40fe8ca51786051465f816b05f100864828e1a801b02d4018803b189a002465c826704d21aa426b81e7171a3144625892d0dce13542d287eb0c6a0f145448899189e1754054899f00d601bc4aa806118fa16a40068083004201644ee81a48063312c5448c5100623134373892d011e01fa006cc4f087a1104127800c807700241348267197213540888c4e806302d401d800918962a241338269170a02e462b85850062010c73f403198a2002405a82611bea1a6c7668197108e313c74981271ae63e547f3800f041a051c05b905b088a3fe401487690d5609ac3b9842120da1e8c7ce8f0d19721754054899303ae0f14346826704d21aa477182151b8e35246e88fed0062353c843811500ea418468f901b01de173c171806d003e15fc16b852d090202bc0fb809909de03b2021cc5118961b9c49680b1011e30ea01dcc4b001209a41338cb903ae186c5c280b918a22f841308043133e18341e28c4f0baa003c33080a90b5e169c62b8c0b193e2804501850f1c7631244158979021632fc19c803b095203d41598dde807700ec07882b3026502e61808165046902de7fc8445129502d662880ad18ad02467f3809080d308742ab4039933e22ac6298c4f18b2227c48e84af00da02dc62c8c4f016a00e4606889f072201a4070835f05c61b144a7869d0176178c1d0833d04fa23ac45488c306e6063446b82730a3902de58b8ae515c61e1417d835f031a0dcc48a40b598b210bc2a4885310aa08fa01cc89f189a021c4278b8d00721b1458c80b5103e27fc0dd40b5913e3134043881f133a0dcc0d5400980123142058cb9512d21852004c00918ae02b662c8be104a502560f181c90129005e00b8c4a815727a40f588cf05fd005e39c801681530b947324091810a02a2041cc4b18be008428a404998962e1462b8ac10092013662b8c1512de310c11a882b01f9012662b8c1506de312c6008b85151238743bc87571d8e28ac50f89050676386c2e185e505fe33d4368400b93c6002a004c00918a5010e44b8f06807b2b3c29f40259896313449686e71512023c39f8d1d004900c67fc84451369002e5488bf112ea2e1445e8083148a010a004c009001627b46288be31996315a012cc4d010e1b9c5c6812a801700943428009189600c44f18025007a002401889e312ea312c6288bf1148a30040128d4d001635341e6836712ea2fc45488a6b0b9e0fec5c28621116220e4021403d9bc203c43c18949189d00c60048c51007a00c4625897517e22a4439f8b85133e22f411a88091776020c408889318ae2c2424f8710807b009462580f10f061a144a48c4e8063313c62880250d06003c6c94025989600245488c510e7e267c45e80250062278c5738c6b097a288c510833a8063312c6288009004a2e144cf887b12ea08d461f8bf10e7e00c46258c510012267c04889751522222c6268c4f03920b82018c0f710122eec14580831022224c5bc82a705da2534388402592ea2a444cf888b189a2e1443d88bd046a15645f8873f01e21e0c3bc877d0f321e5c17a8083189e2de401888a50bba05ec08d89eb102e21641168e0f18d6216c3a782ed050e12fa005c97517e2312c548873f170a00f40418aff1196204425e899d143a31ec36e848680130134024800b001231443428c4b189e00940788783127100966278be10d0a312c5448025016a313a012cac903c20b3401283c50f36194c05680b11d8e21cc62b8ac31086001448b876f1df101260058c4b0012) (ReplayFast.packedGroup 6 0x866268c4f03920b8c1e280011896002438882cd0e4a00bc15b8c0f0c1a1814121801280373c346268c57189e264c6fa8e7f07fa1a6c3278e93042a00a46ee80e9088e314c836905b0002007480d83af0a663f9c56b800b1c1611147fc868d189601347668d2307d63a7c24a8fab00ca02dc6348d4f00622c7c7fe826f1b821c2c5c28323038e210a009c4b5012e0202005c01318ae006c4cf8049001615f200dc01318a600840138c590002007400d8635006a315c02985e3189e009462b8c4f05c600045ba832b0bc612d42718c4b0ef226a4642846b060626843a8873116262974072843f184e0cf427a82d30f76305c4544025804a2e340c04025989e0b8c64a8001003a312c3bc843f004a026c544804480a7004c4cf8ca2804b18d41e284011752123c0124045984e1ef453840278002315c27181f318961de456b8c9b190a313c65182e300da178c5cd8049004e143c00e8c571816225c6258a4717e603245ee87bd0fa61f2c331894d115e220c02288f28093312c3bc85e90db61edc02440219896004c4968c5703e61de45608b8700422a245e586e706461574136887d0d8d01462f1809e8027313462b8001015a0f141a78c4f05c6072462984b500da01442f18b751e0210fc2698c950656136c17e8241048a31fc32189d50752004a028cba118ad013e62b80ad0002075401a83f500da12d40e482e30c6a0d3c1e28ac10a66302c02785e316ea3c0421f84d30656136c1698241048a015a027c3c516f22bc42ab86ef067a37e44f082b50c122e4201fc0b7007d01364c98ecd03450126544835c8037315c2718c4b0ef22a1400d84528087002c625892d18ae0dbc04a8819014619646688729048e0a0201fcc690077416c2c280f31a9e00cc01c80cf07ed00c682d8585006100d626e83dd062500c64c690830f4e00ec018402197da0082018c03500620fda01ec69b024e313a01dd089033100e68438198806b423c6e14033a11e0372018d08f0e8500b672a87728053372c33540258362313a004c00918a10076343801c804704bc627401980323a4c20c875d189e15dc54e805480432a345c186b8803f2a24670401b8036312a006cc4d125a003200dc6db110900660198c4e802f03ac03d40138916346a006c851188d002e625892d0dce2a2404740018002314a004c73915d5001600c8005020d00060048001004a3142004c00112ea31445f8800d00161dfc625891d0e7e2a4400488990c4a08141a08912801b3144005800f189d002e005800904c231640008c511132315c56b84e48017312c004889918a200044cf8013001a005c4cf901b1e1a313c6fa869b1d26049c32784851bba00241068f951f3a1abc07485370d56031c1338cb91dc6002c84781c91326315c836800118a214cc7fc8ecd0d1a3c34625873f1522002444c8f951bea1d645f88975170a20fc4128559117a2b0473f8583042a371c6a48dd1026200b403b8ffd1fde018417184b5030a1a4c30e82cd13ca0e2c0598c2d1c1604fc19340178012314462580011132267c009800d001232e400f40138e7e2a445f88825117a04b2006cc510002002462c8be31132299462b400b989e17540e4800100122264006826904ce1aa40098009189622646288001001a1cfc5f88975170a315c57e8811001608d419b897515222b044cf85591bc2352c45e87991939004e2d689548017004c0008c510016312a009c685003e0022005c99f1802002a006cc5913da1f02000c001001232e401840018002312c0068c51189e003c16d805f007200240e482a5052a2404627800f1802267c54482db170a00f410985e312ca005c009806d095e10fc2bc82fc802f30043c1809302ea00fa000cc511896000401d801b189e005c004806b00020984010804918a100860118c4b170a0024035826704d200046288c571582013400d80a10c6a313c00b899f15120b8c44c80f101d630b4467846f13be0c544828020804715fc1618c5100d600040508635002e313c17183c519da0ecc216841f0a42102404e813d014a125a010cc571582305403e841d00d2100c57c8af519b9006e6278993002e406c006800900d6267c6258a8900023f9c7868f951bea1a6c76680290a6e31441308197108e3774355826b1d26049c10681471f3a1a34771908f1132416c050801b1c16315c0488c15158236046a48dc7042a10640378e7f1c42387c0e38183140e20a423086c700f209643fb876b17ce0bcc1678c6480370174625401780023144625803b000201ac1e68009002e18d462780ef18a20b8c62589e5120212bc0368021129e315c0508c011512107c21680510a420c044f384031082156404d881115f6177200bcc4f01de01ac0048c5105c6312c4f284af00da00041308899003603bc257800900da09846288899002e00d462b401798a2312c3bc80171d8e2e14600899f15120bfc05586dd0b9a013200dc94f0176315c60a833f189600345c2800900d609840008c5118ae2b040268e0b0142416c6278993133e2a247f38f0d1f2a37d434d8ecd005214dc0cb88471bba1aac1358e93024e08340a380851f3a1a34771908f00de371c6a48dd11fda0224210801b0c3a382c6278fe718a23e546fa844508ae1d0453f806100b239fa010c00100d600241308c3d18a2312c3bc8ec718022a243ab8c4f04ce))) (q (q (ReplayFast.packedGroup 5 0x1b42ea800105c6312c496800b113200242df826904ce0d6c00a83c5001e17141f6829907ea2f0c1be838119821502007cc571582314440c8c4b125a0044002400b802a005c6288819189624b40028c4f001e07843428c5705c6002c4a480eb0b66183c6c4873918a62e1c560801180322184008852c8033315c5608c511032312c6c48adb160a1ce4400401598a20014627800f0d0a000400a847318a5005e0008c4d189e0014628800f0d0a00542398c52802b001427884ef0d0a000400b8ee8800b001462840138aae1bec19e80e4800b004c62b80070002314c62580050f06007400f4013800a003c627400b84d2039c1574005989e0b8c002800b00863132008cc4d002205a437086cc8017001462b836f18ae00140038c530002007462781d50392312c0058cb90026178c7808019060a11bc00a40199c2e007a009cba118ad002e62b8005000e314c0008c4f03aa02841718e490016004c1bf40158bc600045ba83310656029c17c401380022dd4198842b07ea0be4045839680172e8462b400598ae02b462b8ac1000a314c0058c4f008e3c343468d231c163b346fa8e93007a313c25a83c51896239400c8ee31c42387c0e3816706422cac27a87ed16260ce4028843e800b00546fa869b1d9a065c0008c53003a406c1d783c51896004c0058e0b088a3fe43468f0d18ae161441f8c4f1d263f9c1718047007a0a3473b8ddd07d63a7c00d906d00423eac03280b718d2118c3d1803307ee033c01c8ded163e3ff413780051b81006e2228ff90026312c41f8fe71e1a37d434d8ecd032e3a4c01e828d1cee37741f58e9f002a0004629801d2036416c24a801a800b35240028ee30ca600ac4ef4021878a315c00085b703aa277c61c847d182e01040c780208037315c7d5806520da00fa00acc570026138c00a40059d2637d473e8215000a313a009c01318ae02b2009c00b0d1a3c3462980131a463b3462684b5078a37d473f83fd1c16015447281671dc60b7c32980f90bb5004e0008c4d18a6075400983c50016315c00d85b7189e0b8c023804b1872277c020818f1582305c010c33d0a6201a4377833916e9006e7868df50d3639fc1fe864f1d9a0a3473b8ddd07d60004629801d20360ebc0098c4d0016382c2228ff90d1a315c625905b15823eac6fe906d005a125401d8c69016e38a41978fe71b822fc46a48b85064625f430e8de6802731346298013000207540058c57193e280c627804b1b0e013a009c001189a314c0ea8c57112e14cc56b83c50016312c5f08c4f133e0b8c03681c9008e006c39c88f9004217fc308860900e60be401180131e02090c2f1890d1a85) (ReplayFast.packedGroup 3 0x31344968819189e07842ea82e300da2e1c52b852d001e002c62b8c15107200146218c5118963134496800d0022138c17d83c7130a002200ac005002613bc2788c2d0002314c00e800b189607541fa8c4f05b62522009c00118a6002c6258c511802315c60a800506aa2b0462781e10baa11cc17185a30a5a31340068b8f125a20642718c3b17b6003c64289850e020064579801280231dac17f8b65131d003e62686e111c10026627800509e213bc41c800b18ae30546258ee91292019c44c8009013e200c2f180628017315c0058c510159002e0028001189e002c01b8c52801700146288c4f002e07846298b87096a)) (q (ReplayFast.packedGroup 1 0x2c0028c5718a2000434280068003315c0008c51000e002a000c005001200046298037189d0026628800b000a312c629801309de13c46008c2d002a) (ReplayFast.packedGroup 0 0x18a200040018c4e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200800600000804000000000000000004000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200800600000804000000000000000004000a000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200800600000804000000000000000004000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 102, 174, 183, 205, 206, 219, 229, 235, 250] 0x40008200800600000804000000000000000004000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
