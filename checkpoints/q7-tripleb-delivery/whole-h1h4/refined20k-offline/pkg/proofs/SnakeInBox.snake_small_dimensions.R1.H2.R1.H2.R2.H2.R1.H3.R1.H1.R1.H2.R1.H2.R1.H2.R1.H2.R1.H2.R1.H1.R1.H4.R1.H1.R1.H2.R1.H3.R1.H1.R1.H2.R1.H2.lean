import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc4d82302)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x123896)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xdb5af24a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c828)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc8589310)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x85)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x11518f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a839) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x122894)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc738e3)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xdd5b3364)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc53837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19226444809) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xed5d3254)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xce595242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xdc5b1360)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbf57723a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13224444809) (leaf 0xf4de2258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da394718a5)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x4f01e)) (.fork (leaf 0x1722d452895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xf0dda256)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c336)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b724c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f23c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc53897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15623445883) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f88e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba24c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x12a8a4)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10a163) (leaf 0xcd593242)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb035e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x6a054)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xf3de0258)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10c16d) (leaf 0xd85a9248)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd159b244)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12689c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e88c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109145) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x104a07) (leaf 0xee5d5254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c48821) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xcf597242)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c456831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc05792f0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19224444809) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12581a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e821) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd2d9e33a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb824c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x17e2dc53837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe05b9370)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd45a1246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x121892)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb024a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5d03a)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12c8a8)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120810)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b23542c855)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x10216d) (leaf 0xd7da8248)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd0d9a244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14a864))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc758723e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568ab) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x102a03) (leaf 0xeddd4254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b448831) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbfd782ee)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x15224444809) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a839) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd259d338)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x143856))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdf5b736c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc357f2fc)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc658523e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xe0dba372)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb5d64234)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xecdd2254)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10f1fb)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b124a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x72064)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xf45e1258)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e639c71863)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd8daa248)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc53837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x13623445883) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c145) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124818)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5)) (.fork (leaf 0x1e62dc59833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xee5d53a8)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6589b)) (.fork (leaf 0x11018f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x122814)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x15226444809) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12589a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x123816)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d88b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11a804)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb836e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278a1c7c12103050e364bd8604840308044f1425f93ae210c25b84e684b3097c12c81808707068c18e86e10ee50216042847113c90dfe4ee814f06c208f2130c26704c104963f581250fe10dd64f0897d0c090dce37587ea86e3080451d81fc86df1fcc54f87f086db25e43cc87ea86af247c1aac18913b90d1e316831c866b1dbc54e8772865f2544555894c865b224c44a8182863b1dfc3bc81a286370a343f58978862713ac4eb43118ff60c42149c293052a0602095c12b0fa20c463ff81a2861f13bc4eb426184c20602186c7970f36060a185c89113cd04ae4f287cd02561f42183c28b050e0602070c07f01c10c16131824e851f0a44147818086073a4c751423f847e3362180c23f19ad0bbe11f8cd485db08fc66942e5847e33420ecc1d917d90b6e0ec8bea858f07645f442c583b22f9a161c1d917c907ae0f58bde858307ac5ee42bf83d62f6a15dc1eb17b10a8e0f58bd683e707cc5e042a183e62efa14fc1f317790a760f98bba853707cc5dc429980162ec214bc1c116b10a160e08b5684f707045aa426983822d4a132c1ed166d088e1118b2684af088c592422984522c62119c229162d0786584823303c22bea12ac23315ed092e4e7824a80bf274c02f425392f21bb446d424f85be0b32122c5290a5627da121c9e70dae23b445642418dae23b4382423f999a0004667423d830e27720a9c9d302a2054a11dc07f00f108ae5978b31042b11bc4ef41f3976a06ec5db41eb97a62f540a8c9dd02a215ac4f041dd978628bc5e241d997c2071c5f140c9897203244f141d597422e7c5b98a2b16e903be5c480ee8017002c5cd8b8903ae002c11681c1173607545a48b5916d6002c0e081ed173607545ce8b8117062dcc5ba8b6716ae08ec5a341d796ba289c5af41d597122cfc50c8b40801708f40ec81c116b608b45a6822b167a088c596821503ae07740f581f303aa002c7508e9f1579002e0058aca83ab075456c41f383e62b8a0f5c1eb15e107760ee8b0083af075c5884215842a2c7a0ecc1c1045a07b4111822916de2dc45af8b5916922d2c5a08b39164e2c6411f81e103b22be457d8af515d201ec573423f96122c14280423d838208b40f68b85170e2dcc5ba823916d62d645a5823b966e2cbc50a8b3084732dd45b98b5d14422d7a119c23315ca069c573423383b22ba20e0cb4f03822d42116c1ed04562cea0f6c22d046607b40f081d916162c345828af915f62bd4574807715cd08ce1148b1a845b088c594422b845608a410a8b1c8457088c59542299626000c58a4223964206e4591421583ae07b458741d783ba075c57f41dd83d6077457741eb83e607ac57041f383e6085474f8e9d157508560058ac883e7075456b41ed83ae078457e41d783ba075c57641dd83d6077456f41eb83d607b474e8e9b157107b60058ac683d7075456a41e183ae076457541d783ba075c56e41dd83ba078474d8e99156d07860058ac483bb075456941d983ae2b6c0ec81dd1d2e3a5455941dd80162b020ecc1d5159d075e0eb81d91d323a5c55a41d980162b0a0ebcad103ab274c566400b939e2afa004c00914c6002a0e9c00914c2002a0e8c00914be002a0e7c00914ba002a0e5c00914aa002a003c0091482002a002c005140e001a0e3c005140a001a0e0c0051406001a001c0051402001a000c00113fe000a0ddc00113fa000a0dcc00113f6000a0d3c00113f2000a0d1c9d513a227ca0c2c9d3139e27c20c1c9d113aa27ba0c0c9cf13a627b20bfc00b138e00220bbc00b138a00220b6c9bb001505964dc800a82bb26dc005415b9366002a0acc9b10015050e4d5800a8283263c005413f931a002a09dc923001504e6490800a826f2204005413590fe002a099c703000d04c63808006825f1bfc003412d8dfa001a095c6fb000d04a637c8006824f1bdc00341258dea001a091c6f3000d0486362800282331ae400541178d6e002a08ac6b50015044e2bf8006822315ec003410f8af2001a086c577000d042e2b98006821315c400341058ade001a081c56d000d04062a3800281f3150c00140f78a82000a07ac4a1000d03c624f800681db127400340eb8936001a06fc499000d037624b800681b7125400340d98926001a06bc491000d0356247800681a7114400140b7889e000a053c4490005029622280068147110c00340a18882001a04fc43f000d027621e8006813710ec00340998872001a04bc437000d025621a8006812710cc00340918806000a047c401000502361ff800281070ff4001408187f2000a03dc3f7000501de1fa800280eb001c1f9800480e7001c1f8800480e3001c1f7800480df001c1f6800480db001c1f5800480d7001c1f4800480d3000c1f3800080cf000c1f2800080cb000c1f1800080c7000c1f0800080bb000c1ef800080af000c1ee8000809f0f44004404d86e20022025c257000901261228000808b090c0044043847a002201dc15d000900e609d8000806f04e40004035814e0012018c0a5000900be03b8000805b01d4000402b80e20002014c06f0001009e0368000804b018c002402380620002010c02f0001007e0028027000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16b645789e68b27164c4ed459b8b36276a2cac59513b5169e45889e68b43074c4d74599801226f22cbc67713c515e62ef89de883f229c4f341ff83fe278a1b8c37113c50a7e0dc845884f719e44f142298cde278a0ebc00907b5011e023841f13b502c614f80b117522eac5d08b9f03aa075c0588ba9173e2e8429041d793ae047c5c48b8f16f208a405ecb5d017a2d7a058c57904f62e240eb827b1712165c2bc80b104522dec5b082690a6208ac12b82330a9609545798a0b15e9165e13d8b890af2275c5ba8b79016208a20ebcb7316f2075c11440b196ba02c45af45919b1e120c6c8417982f2276a138c26b04e206022c7c0c5018206021b6c6ed06d9162e4ee8149047916264ee81450326063a2c3c9a1133e0b2a1cac39513cd15fe43487090ee515f64f4834314920d022a5c54b160d09ee13d8b928a7f14fc733457b8a7e39922bcc27b172908ae1158b328a6314c45a1457793ca1b6c42987cc8aeb277c30b85e28ae7279417586db0fa915c663a861b18ed15be6c788011b2115b600281848ad732cc1128cb08aa3320c6428c7518ee31a451e8c608a5334f43c08d3e89e718144f044cd8596287c16a440986c20bd21bac31d0a52068a19dc0c7077e080a0c6c18d13b90bf64ae895913ed0bd61a18a4306750a663fe87f913ed0a1616c82f505a909f64f0848906e9089635589e3044a2784357426593c6081c2274239836e06d40c0422d85f60bf40f9c4890a1507b615a880113c907ae0d3840883bb0a0413e82ca83b3277c2f38a850bc507064ef896101df15642ef40d193c2159c30a8608801707742a881d903d6088c5e881f3050a099400581ed045a07045d88b9f17662d7411c80ef16be2d745d08b9f165e2cc406884cd13ad03be59b8b4b01de2d7c5d08b4109e503be5ac8b4716ae2db45c080ef172d09961328b67053207545be4285853207541428b811732002c5d9455197de2fe20eecc0d181615445fd81dd17f915461118bcd05820b6c150cbef17ed088e150855104f62e641118285170515465d7827b17262e245d68ba1145a2e7a13dc22316fe2df411c822983c22d8a111c1e104ca2da20f0c27b0aa215ac11182290a9607822b5c22b166915462988b448a972c0c2148b048a9332fc0038cc08a8f33e40028cfa8a8b341c3868d088a87371c43a8dc88a83279c71c89131c6d14fe4f38e6309ae398229ece8303a63a1214bce8b00123a32142c26516da0a5c298822d16910996142853d0456099229ec531168d08ae59789df166208ac04289d68a7733ac3778cec83b7076c4f0453993be258429bc5610bbd14d60a38193031914ce4ee819700a20d52298cb3f09162d020c4cb9f174214ec29a81a2830f34dc6a58d4d1a7a34fc6988a4b1a5100ee4ee818700760622295c9610b6a2542294c6d50e8d141e30b8615063914163ba876f024e10940d144f98f0613e2280c4670bd113fe2f289de89fb15842f244f98f12068a27bc1510916180c0ed44f593ce22b454c88ae89df138c31783ce89db1f2c4f244eb8bba277a271c6330c6e0c7226fcc7518ee18ec4ef44d98b2e276a26bc96f13bd135628784a509a7146c0d144d1818e0bec16744cf89da275a0fcc9e303520f0c11081f8899305340ed44c186420c7c0c044b986920d344fa44a58a1e035c28544a3833627720fdc1fb040628fc33d44a18f9a279224fc8a913cd10e63fa84390fd5127629b853913ed126e47788eb11d223b40d185310a6627da24cce1b11e2387224bc9e90686291c19e430b861610fa0f4cc7503d231da24acd650f82359a249c5a90b4a27da248c9e30b061744338448f8e1e060a246c68b0ce1120e408880b03450da64ee835706d211e6518818a88eb189c4fb447391e623d44fb4471985230fa1c6c9e10ace0e32237c47d0c15112e2b4844a88c729ac28a445793d20c541af843e88ab1f544f2445393d20c54228c361087d113e0fd89e2889b27740c78a3306a9112e4bd832d0893237c54e88e2888b0d844f441118222276a1eec10107b9110e2c184418aae153221fc33b13d1073e72581cf1c9910f64cd89bc887728dc0fd443981b604ca21bc9e3043e0f8221ace1b1c3a23e447d81a287eb1bb44bc83f488672534549895288630b3c52682ca885f35846bb41cb9baa072c6eb44079cda101a216c6db13cd10ae30789e088171eac3da82ca87d70fac73b440787d639d2202c8eb11d227da201c4ab09d1100630a860e87ff1d7c3a9874087fb266c4bb86a913790fee36e89e6822304440868592820b04144ed43f192f20fc21ebc3d713ad0fe6252845887ef216442182cc87af0ebc1eb83b887eb0f643f543f393ba0d9c1aa43f18dda1faa1f7c73f15421cf21f6c80d13ed0fae73881d11ce5041608181050b250fa62e985d103050f663d983d887cf19cc549867887cb142c53c850c87c717342e5818287730ee44eb43e193c606b41c843af90860eba1efc0f50fed0f7607b859487b31ec40c1418f831e27721ebc69313bd0f5648889e687a303b408681a2879f1dec3be89f68773139c53c84e4876703c40d143af90a221644f2828905990e863f98aa90fd904ce09981a283c731d40f18c7687331db4550876a84bf275c345825e872f276c2c9874102220c721cac6db12be22a20fec1fd13c504ae09589e487270cb4129439183f2) (ReplayFast.packedGroup 6 0x73636389e0839307240e6823c8e9327944b68576816b02d405c81808e67247c19f47319076211c202472d923e0d9c3b5472393ce16b4360809b0e4302842c9471f836606c434e47058ace1812311c1ad0d85187618e86230c391c0e20881ea8e031a8435484048dff129428780a30d811bf622989dc8df716142c181828df303c407a80068def104c0f546f58296174a379c9e712da1b6c2fb44418b061102312c9e50db61892200c9e10ace1002378c1a3063a1b8c3ba46dd93ce169c2d686d70abe068a096c5ad025a127a36ac55f0bc11b2e443888903051b2636885f88d8f11f430b86c588562a1c2ff46c381761ac2360c8ed11de068a22cc47708b1085610a89d68d7f089410f85e488f3277423c83548437086c11889f48d7b00f405c80328d77177433d81ad0d4a278235cc1b303620602114c225043e08a235bc6a10cfa179235ac1490ba51ace0c9819703091ac610f82070405135e26b89e68d5f22144f3403f807e00ca355c4bb053d0bce179885313c91a76139827503011a56446888f03051a462da89de8c3b0f3c30e831c8c5f2234313c6e70bf118964f2883d094118864eb80e91426038a307cd6b1b0918366b58d7e8c17350c6ac456b9a3234b22a4cd191a6515162a485448a9731ec648454798f6325a2a0cc4f18c914fe6278c6a85370a6c61f40b38166306a29ecc01183514ee0598c1485cb300460a42bb84ae15ac6a2425784ae151c69742578a76095c15d82e519c514ee29d8d1a84af112c12b86271951112e22186251925110e1fc862118f90fe6161860f18cd0b0e161860d18a10b0e14d860b18810a6e147854b18550a3e05982c3182d08ee0dc8011051e08ea059c2a30536300a03cc1b9016601fc0d58078879b1ecc23081b90b8612141fc43cb80ca017422543098376223c2e88442849b0c241264157879a055a1a9c3cb06a5084e1e5821283c30784317423383c22e3c1198541174d0a8e0f082a30a7a2e420e7c1cf0a7d18ae0e7862a8a87150c31546899c2e38a2340ce191c4d19fe70b8e268cf337c470346779be2381233acdb305dd19ce6c68da28ce3362c6d1466f9b1a3682334cd8b1b41198e6b08d788cbb34e46a746599a76353a326cd3b1aa1192e1638d24847f327411f4647993e08fa321cc73190d18f66388c868c7731cc6444637988e316a005c00b186d18ce0058c348c5f2e3c15141e18c5e07845b2462f96c22dea14bce7b052d0b6e73c8296858339ec73f42a19cf239fa058c0b1183d09560588c1c801702c40058c208447095460240b18c5e0a8416d82c10162088c5e7462f84aa3022316c255180d0a5e73e829687d739bc1f5453f9cbe14fa315ce5d0a7d15ee72d857a8c5339642bd41cf9c6a073a2a1ce33039d14c67178530860338b418042ef9b8a0bba176cdc305d9072e6e081cb0a86373a0e5c1cb1bb915ae69585478a76345a163cce9058d0b1667382c4857f339415f454599c20aea29dc2e50a8a151c66f853b19dd151e2a38cfc8a8b1514685423f995e08fa14eccad053909a665582688a93329c12b42e58c4e0b942a48ca50ad632d22a4c5491985189e647862598f21886631860f989a183661e860b984e152e60982c385362ffa151cba504650a6e2a0854b05860a8c5e38ba30535152e5f78bf08a832e3429ecb6116ed08ae57a822a86072bcc115429786060a5c29e8e88852f0a5c74843038606150429e8e868a830a5c74741cf839e39242a08e3e839f073c72945318a62391c2a08e3c8a63073c7284301860239142a08e3a8603073c72742ef85de150c6e942ef83963782176c2ed0a863742176c1cb1bbd0b1e16382ed0a7633da176c5471a090b1e2a28d12858b0b14163853b19e90b1e2a38d02858b151468842bf857e0b1429d8cf2858b151c68042bf8a8a343a15dc2bb057e14ec67842bf8a8e33fa15dc5451a1908fe11f82bb0ad632f215dc54919950a76180829d0ad632ea14ec549199109a617782690ad632e2134c549198d095e17682570ad632da12bc5491989095612a82c701622f2c15f425597de2fd2119c233058a0aec14e8bc884672fbc5f9422b84d214c41158257046609542a545638ac6277a304c88b13cd181e720891f1c8515ce44785590b82153209ec1bb029204f224ec2e30ae5117e17189e512be15ca22cc1b908be116224dc87510260b42054c1b90152022c03c44418376110221ec8e911d6127424d43fd8376052c09e4009801210f21edc00907f90906002824085eb0bd44f4436386c6002417c83b707b513a64eb84e914de0c3a1eec3dd13b50f9e1f389e28c0b18344f046038c1227822f1c5e313bd17862f089de8bcf179c4ef45ff8c1627822fdc60713c1001e00386bc8b3b16744ed42a5854a27922fcc0010d9117de45589e68be707444c843d3800a1c120e9c1d307a5039607289d689cf139c4eb44e589ca275a2f8c4e913ad179633a89e28bbb19c44f145db8fa627922ebc7cf13c9091e00082468bab1f444f244478006111a2e9c1bb02790a9e15389e485530aa44f242ad855a2792155c2ab13c916060e385808b9f06e403c40e981d2275a071c0e313ad039e07389d68067069c019418b831627720bdc17b13b505f60be89da86870d0c4f4433d867a27a21a0c34113d10cfe19f89e88a9b06ec2a641df83be27822e6c8ad13cd))) (q (ReplayFast.packedGroup 6 0x13ca4dcc9b913cd27064f3895f110a26e24dfc68513bd0856342846d09cd02160428214937b1a0c37d85dc937716f44b18954937317dc54185a6936f17244bd8954936b258c2bc49b38dd617e24d8c96112a926be4ee818b141a06324d6c70f0d9104be4f381830d2a04ba4d5c22f0479097e4eb841b04bd26a6442897912a92276442889c934f25844f3417d82fa158e2b189e6913b25e41ec89548ebb14a46a345b785c60a343df44bd897a1d720d7c5b7035e2782412c9e3078602ec44e44d38a32134a08ec50f14e6144a08dc11b023a27d208fc1d50546047c5c447c5860e1f3233ac4bf0b0a109c37b4043808a010c1aa40c9815e031c4eb80c904f50c0e426885713ed088e1818c1113ba276c5fe885b0446306461646078c0e1f12316c8250ce90c063038300839720940e54545860618b2221c8290a890afe41482be84570c0c1158443192d0b1641482c48c9720a43254255860609524d2c303044502ce1158303016502c618180b084af0c0c414822b04ad0fe6181822b07f10aee115830310520aec6ac453b84560c0c29d444b860608ac225487984560c0c2218c9085370c0c115829a851f0c0c115828e85470c0c11582a283ab0c0c11581d485870c0c11582c318d518de00586368a87181c2a141cf8c0e073a315c6070c5514c630385308cf321e433c467790f219da176c82505d90bbe4128db505dd268e43c8dec934321e46f74991895e12cc0c1435d90ae168211ac3b106ba0bfc11a83b703ad05360a685d283bf053c0ef420193c607fc5148200922f16f44f185b513c2087c48b8a2903fd263e2a88c4918a5263631c86350345262e4ef85af1313185c0ec40e7923e10fa072c0e714120392367c6e90d9d17562eb8a950ba922661b0814b047916764af88988097012c0c244d993b6167454184d8810b02144ef49878b9225f44a44521974214845cf40bd96ba2d7c05e84ad13ad25de3608885089125ce1e1830492e3221436085ac92df068c36f843892d7278c4b2c21f03fd24ee24c8e2292731b640d149338d261652479ce1b11e63872494c22b0606304414d4927869e249619e8a57067d248e4318836868327a41a783409243277410f8919829e063248bc5b50b7a27840d7821f040123e61f58629080e23e2489c5fb151613ca485c4490dda101448e88da920f1c1c38581828b6f16dc4ef48f78c2e11f4301463390e2218c218400b860618cc4838c0f120a23dc005490784aa002a482c85b17f521e66f186091bc90c0e5e189e70ac62f12115c22b10f2275c20e8302904b36e46db882511f721644eb48f99d020a5a47bc223016120be4f180ad044e20ba47ac0bb0f9923ce48389050345047e5d0811f173d04be368849e824704bc09187ec8f4f1e9c4f048e7807a00ca46cc0970142143246ac07b00ee142a469c511012a142a3c7c9d70a36105c3c788cf94da17c23dbc9e108fa1eda466c51d0a3e27da3c7c78f13ad1b5645a8a6d0da923260d1842509a9231e28c847d0a21230e4f389df00da01c42af86dd022613fa460c361068922e64eb869308360ee236ac9df0c2a1b5245ac9df0c2a157c27f46999226279a347c68f0d320f3a458c41d006522be4ee805913ba0dac0a7823c915b1a6c0fe48ab8af204342f1425184a2091a454c425114d01060208032914f12241f2486190ee09144308493088d1496292852313ed22764f1820703f91f2e18e87cb0345226e18e81a30dae1d1a44bc89713c12266442894c912f25ec382481d903a1d1a448c4890c21222e1d6839a80f3022c03c488393c6087c1c848818fd61f443fa80db034521fe4be887d89121faa43dce0f1c3d069661181a5184911be60882e48467277c2f08a810bc507864f0831d0a0e11ba0eac1e103aa08ca40ac207102a277a43cc303008e08aa43ac31d0f7121ae68e8d3090cf308c2d18c2490b7308c0cd8c2490ab12140c1484f85420b6a425cc4b18a521162ff810909e5115622a80eb09411b3e36785f8907306a40d581808edf1dbc54d8770906710943b7482f93c6081c0fe482d9ace35ba414ccdb07f63372412cdb705e636e2411c7f501b61faa2a7c54f0a9920864be848904fa04242ff47f18c261fc240eca690e89205e2af88ef083d1c164f086150e0920562b089da9023109c19a480b840e276c10584fd13bd20062a681828ff3043c27f47f383460c4437087f68fe318644fb47e19b0e36723efc9e904da1e023edc9e3044e0e423eac0590d791f4e04d80930a191f4637087f5025e1dd21f0c22107c11f3e18e81a30dc21dd23e6c2e305991f2e36b87428b37165404e859a8f93384c71147c785f613320f6c1ed03091f162a1853107d618a4150840705b51f0e2b085928f83185c0d147bf85a2291416647bd98a631a23ddc5ab0b251ee63a08a950e850ece4f48361087d049624487f1024a0ecc28847b78c2e17fa3d7c43713c11e9e30b84810bfd1e8e4eb84170e821d3c0518a6d099d1e7e230829e8f37127c08785a68f27145453a850e8f231b6c39fc73f013e1d1a3c7c4170a36133a3c6c51908fe14423c4c9e50db625b425047818ea227a23aec485053d1d6e4eb885108361d664eb846d0d26139a3a8c367087d1d3e051809f0be1037e2bc80df09fd1d364eb851908ce0c4a3a5c9e70d821b72363c9e7069e276c2b089150b59) (q (ReplayFast.packedGroup 6 0x21e214dc0bd15a60a6a0eac0bd03a911c6569847085872b4c05e82c28c6f2b4c31b400b95a6002c6238c5c87d72b741f5440795ba101a57cc79d1ab92bde5698c4495eb2b4c6214af38f3a357a578c8510f112bbe37186f114d61dc2231c4630a212bb618e876e95d721bc574c4270ed513be37688e4868f13bc1a383ce825722ac0954a25859a289416a47c18c2a1f02573c4ad018e179215dc2bb09d6043c08188e295cb163c1654ae3895221bc3c688c88577042408988e084af2b4c3ce80bd04ae182c38882ba91f32b7431588f88d8720e43614ae18ab220a256fc5410a8f151c13447118e2234a256ece69130a39aa3cecd5315ba354c3ce8d5495bb27941468d5495b731bc2a84ad993be1de43bf831d15af119c1e8c3d10ff12b5611281f10bc91fe61898a67061d186e08987f883cf186c0f389e087a315e41e885e295a730e40d78c3a95a327a41a7833c931f27846308c6d131d2ade4288ab6959f27247094acd8e261c540c14acb80e601bc36089e69593279c47685a68a97152c22149b993ce23b44dc41e598ea079463b4ac793c60884063839085a70b4c52482d0943b06bc54989e3078e2872562c6c113cd2b0e4f183c314390b3e17d80af059d2b061df88f495031a6419f45f9830627642fc42a39086216416a428f817a2e24290828e823f02f4151811e8b7f31546348a80835f06bc2df89e2957f1a6c69a4abd93ca214423684ec95770b8c05782d0957316e42dd818285470a8c2904ab788221d1255ac34f067d2a7e16a8a2905a5238e4708a9f11c529861348c7f192900c61528031055909a6530826888872984221429d94c20a72323ca610c8d08fe530823e84af298412b42bb94c20aea4abc9571199033e41a80cf05992ace4f1821f07212ac606280550065074e1cf81d2955b278c1de8a1c9557291c0968113034500be015802f03b52a9e214823c916301644584a9b9106278254cc86f06d92a564b1879912992a464cf87ab1291212e64185510ae2212a545c96113bd26364c689de951327a41a7833c943b278c4b58a1d11052a0e61185ab18491e2e69e878b1a7d2a066408c490a81107e34c841e91bb236c55688dc94ff257c4d44a7b841e08940ff49b7933e26da538c151100129be2e085c3030529a62b4854c94cb1ed44a44a6393ba087c1bf4a619946083c65040b18162304460c4a5f89661c0a400c695100129761dd8a5985121f3252bc9e70ac21b6c52ac41f14a72ab424f4a5189ae257c1544a4f8a4e14b40d14a4d878602ec2184a4b8912234a070c9d7030202d40704a4793ce17dc54b85ac8b7f16fc4ef4a45897612fc0c14195833206544fa4a438fd62a943f64a4190e2218c16a483190621c341664a3f8786080a51ecbfd0a7a276c6168c2f10b6303c1724a3993c602ec103843b93c610ec0fe49c184b627021f0c3e113c528ce35284a90a2128c6254867a86e71ec41b948058f6a0c121f6c80507d928be2448a2f087a101442f811c945f1a8c28e851493830b7c16a493993ce257c36089711382157449c49a1862e0c6434b486190de229a3efc9e907861f7a321c9670be518ee321863b18ea31dc6368c61147a317a414c9e712c2127a3d0c83d0f4220da380c9df12c2037a06ec5f101ba139a37fc7010dfd19e64f3840513ee259c2fb4677884a21820fdc1fb0bb90bbe1778678857f0bbc33b426984d20afa12ac255186102c60588c328cf3268433c42c79342380a162c2c510520b1c6934a13858a348a34dc2c51a410bb66d882ec8d2f032c509420f8d2e277c34d820f13ad1a5e4ed869713bd283e0368a0e92e325c44f34a2190a2288247bc8f713c11b3e38386ce924f249c4f4420b840e082c40a85948dab1b544ef482190422782456c68511591ade25486a10a3a143a311c3bf0c45114622889e88d571adc4f1462f8f6218ba135c5bb08ca1aaa01fc267007d08ee006823a84a309ac1284a0580aa281225ec7ad097927464e889e28deb0c6437a45d58baa279223bc5bb08ee11743554a2d835e19841c8453d8a8a14f2489c91313c128ae11089e092a725e44a9494f92c6253a513c97d129d288e18b8319030128862368a1a943f105c3a242478982091a50dc6db12da1f5a2cec79912f2167250cc979065d094618b8250942f36bc1764a0f941e279a50ac0590065284e0668180941f1b042af85f6941b15642a64a0b91da1b9446f49fb93be27ec2bc4a0985f60b5a503c0bf01860602316c62d0ced281605588e685730ae42b789e484970fec12549a39b32072e4d18dad0395280e4eb831314ca133a500c6a50cf527fe2e385c503050ae66c782b91b2124ee49d85308e2334f45258d3e891f1c4424749fd80b627723cfc9c713b916ce2d984870f3d275625884610b662752072c0e513ad27ee54584ea93f3278462f857113e731a463f493393b6106c49949f181961a7208fc9d716ea047a29ac53513b927be0f481e313e927b64f3855d093d27ae4f088d3108a04924ecc7a90f5a060a4eac7ad090e0a7a4e9c9e712c225c22a8cc850aa2317c63449d183fe28741c849cf93ae1a4c4e7440f881e07aa4e7c9d71086106c2f849cd98ea263463b49cb9b3a388c6d78e1305da27264d08e00938f0d9c11e45a18d0e24342d049c590c61faa246c9e30df612324dec06300ae26f44f149c38d4a) (ReplayFast.packedGroup 6 0xb4616e82f705a12c2662989f885830b044f449458b922532463c5b515290b061318a88852f0b0414b426b84d6279a235c27308d5083610689de8e931c3419e426b93d227743a4826b17210aee43788c684d70d841b3891f13be0aec4ed8a3904d50aee4eb89df144211b4376896d10de09ac1cc89e3084a087c0d6831103fe157c1078579057625121b7c98316122c0418e876f01261d12135c6ed10de09ac1cc8425084e1b2c367818316ae0c441b7847f17252e56256820f16bd05f6298817c97270c741e94b9193c224a259fc7070e162e02235c9e304722cfa08dc96d08d503a608d80e89683151c5a0822a971f283c18e4b1b8d0a0762235c46b16351bc618e86f1084a0cd25c6c7f109fd0bb66cc82ec886f278c34b84369717242447485a6970f098c5684a09815e28223d0c8710f412e165098d3494ef366c17648ab836602a2106c46d0d0a22aa0e9c20d03a510ae53b842a8bb7163c504446988d2176a3ebc4690ffe1f5a3e4c62d0f912d362178af716992e0e2ac8a469703060c3658559093d2dfe11c820704052df629f85b096f71b4c4d944ef84c6032c06684c115110b6e4bc84ee85430a8416d4b798ad22b325bbc22515c5178e50385e296e327e45914a4f9742293c5cf4b6f8822060a5b6c9d710a2104410a45b984b62822077c9df0b721a140774b6b83aa0b925b4cd3516cf352c57b4b659af618325b1c28905be28925b0c08b0b9d25964b289e28e930eec4f446219a2a191a074c0e901c61884042874895e7260c37688dc95a736246ce46478a9214a459a44a78e16129c56942c58c8e0b1211fc23f0589192e323864a87d708fc32542c187d60b02150c3eb0541198e579866296732bcc6ba4af795e635ca12ac25515ed02c60588af6853b326c14e4af5985e2bd20bcc17913ad0f461e889d695b32b644eb46bb835e1aea58fcb3913c52c1e58389e4945716f45154797963e2792313c7970c4d2bee57d89d687932ad44f440cf8792033a216c34f0d3210b41f74a0f80e2283a48bc1af122d06f60d781bc8423083c10843238c120c8a427c84f13c502ae44480aa94ff29fc4f24b5f8ff2275a56ac4c515a919d63858674913322644ee4b498b8a22242b4844080bf10a402f44439692110a5aec28915752d6e2b489c296b30a2417187be9387278424489c29123260c2b4889091c7279c5ab81a30d82090c07b88e296af23bc2b288e296ab275c21e86c108d21fe25a9c6a515c521e643c844296a3322c5914b4f98fe151a2d8c5b10b7d29d66bd8d8287a70c4436083d3034509a61f48872849f0a24127422b845609a219dc1ad04420cea10ac21513ad234e36088e4918f12244c188c70a22234c36088e311ca159c37284d28c6302340c144d589a629d426a44df98ea31dc26f8630969b19a46c3862d1b3a1f2650b8e0913ce37cc24c87c896970c4451045db8ffe176a238c4710a7d2d266248878968f0a244e04a4394de2a5236cc5310602290a1e9c6e50db20f4a111c22315e928f651e8af4909f12a43528b388d1f158c2f045b1968231fa203c9dd1822216c12b417d839e072c1f58dfd080e213a0bdc17b02fa16c22f1c22704050d1e4ef83470d1e178a5a2c1cd0e0a068a539ca7301a12d0e46687f8968315c463041278dc6049c47249fb91da1b8c472478b858e384a102c205040516c610789fa815716c405547879a7a34fc3c58786965f109408e409b8136139a57ccbfd13b62774608885b165d1d763ae8af8967f278c05d8264807b00f44eb4b3d9a622cd2093c131024d2cee64c829c967316bc34285e4966f30b457a4b359a8e2be2599c2450d812cc6212876c965f0b942384a0390a2280a30ac56711de157c2c0c6150b012cb63398d9d0c5a285c3e4457b88e2315228ac4710a81101e70784071c3e0c042bd447d88fa1452595c57b080d2ca668f8d30964f351c57c8d6e960f257c5834b258d822382591cc9504d1112e22584428f9319fc4e487c90c0d280e18e8a029643105c3a04b1f8db6257c22a40ab8ad2283201fc055015600fa58eca450306109c0f544e389c60d1a305c18304d71214135456b8ad6182a58dc7ff0ba914de4ef896d0a6d079e63a81e718ed28ae4f181af0b6a28ac1c84b1990de122428849018442031c1c848fd91fa24044fb4b17843e2782586cb0916192c56212874f0ed92c4e4f180c70fb518c631889f692eb25d44fb49d1844a2742588c56113f52c3e06383e0961b2c34464409b81360c4a578c0f5063903be236896d01dd189e369862694ff11b457840ed81da068a521c1cf0af6290a439c79914fd16664398598961b01bc0398b009193231c4644b0b80de2322584c06d00e22c02583c6db09412c164f3806d00e2157c4b84b0393ce1b645644127824e2b7228ac07300e2134c28a8a6b118d29d653a851496031b0447284490dc6159c0d14aff8ace1122501c7b9082e0dd20bcca03099e10740bc4afd884e0472577caef03452bee25a841109cd2b763b88a6b0ee92b4e21387028f0f1e1c0d1421793c6081410b81fc92531bb44944a4387d6101c427492990de1e762448983148518a63148406817b2b4c05e89288c0f2b74303460b8f3a182a115c0bd15a608aa331c79d0cc510be3ce842e816702f405943f9817a2b4c1fc453b817a14ea225c0bd15a6112a43cc0bd15a6)))) (q (q (ReplayFast.packedGroup 6 0x253c5578986981316f4603c961129930164f18239140e1f6a601c9df0b7a277c2b086830e01091e1238180980301fc4554bff90c625e437687ab104525164bd894497f315844b085ac93db060402c8190826727b409985a68d8b27843f885af0d892fde7118e131392285c5faca751b3d119623289de922b24544f34bf38d320cf2274c4e9061e17c404282eb05492fc6403880f13ed2fbe36889b297db06bc0d6832e97d716d44bd832e8a9b160c2a64be98ade359a5f3c5b1164526d634189b497cb366c0e549b18b7a26c25f1c085054926d64da89de97b72f6c4ef414793ba1acc0c28147135d20a62b0882897bb064c5ee434186ce09741a04bdd828a06325edc5bd0d0614e25e3c07f01c92d564b08b118f5626a2581c9e30cfa1a7c2f24ab793c21a944894a8993ba0d9c5ed4a0981be186c0d148f993ba0d9c02d8bc0909727a41de8a88840f083c10384e684b3060412c8a148feb314c4c78c6f10951f5e4ef8693162100b616584cd095a275a015c02b005a0b2a2d8c11f0a8a306459b8c55058616c44ef478986320c5c05a45518a6223e2272c41b1222167a24ac2e314110a7e2dd829e815306cc05489df010a01fc3c4410f9746267c4f48e2b1b4a2f744f38df30db6139404e870d04da098c13a82731a5234543cc849513ce027438689e904da2f744ee8a930fae043c2ce44959c12221424c89790dda061c43788230fea176418e88530621061e376856f1af614a44ed89dd17fa2694058800b10b6304460c8b3718b218ec4288b75023e2be462a8c6f0aa2192c32e892913c2318436185bf19160a74591869b1a3a061c6988663166a19a459c862d1b0e19fc6ce8a171392384c7118531039e0a8459583011c3e383c6fe81cb1b32360c6b7849510de1fd2429c6db0e8a024c19a886e904327843528820821f21bc4f386db127e1e5c34c849f0b4e043c18e88bd0a091f5e437847f06d903563ff87990b3a25e437688230fde21c45ae80d48bab21443eb40d581aa036c2ea479793d20d8418a857c8bb3279c03688ef17c625da250c6c116661094287445f93d20d6c22cc349067d02762728bdd133e2a4c4cd8995174611644f489db13ba0d9c21f860913ce1b6c19f86990b4e127c2ce8b8b013911663cc84e513ce2f744ed89dd13d2267c549899b132a2e8c22f893f126a114c37684a10f321b3c4f386db1716276c34c849f0b4e2c0c08786ed0f3221bc04e80e711ba0e6407b8425084e291422c818289430cf43998389063e0c841c58537099a02d4171857710e202141cc84290d7a13045e3836c88bf16744f3445988b2068a04ec10f0f321b6c1c4831f064214dc42982e308be10b43cb84a106220a64599809d0d42001c2ec89de89cb2a4c272859d13cd280e24f85a7021e0dd22fbc9e9062e1142272c9d710a2279c36d8bdd12821f5c4a08935127e275c5ee89dd133626545d18a03156e275c4f386db0d9e26442fb89d710a21b0421e841709ca11b44ef45f78bee03dc2244ab793ae21444f489db156e1a642168b03082e2f9255bc6cf16aa275c42889e70db627a448f87330afa1c341318275098206e450f8ab696ab275c42889e713f62f9420b85f1087a0b6a501c9e70db627a42298361062a1c34131857d0d32127c2d3810f14052ade5aa897717ca17dc3bc80f7156e060a50fc77f143d2f964f386db16aa25dc0d18be3820617da5f0c3cb03052d061fc8b4090f3318443c4bdf90de11fc3fb4bdd92c6277a5c8c2ff05ee0652558c1810d3a2ac230fc61f0c3923ee68a8b9091f318ac47c862917460a82374c47b053d0bae17588fa834b1ba4364419f984630944ee81a5033d2a464bc8a908d2306bc559869113c12f6e0cb805308f12f66376886f0ed52f5e1448a64977b277c4b085e085fb0bf45de4bd590e20bec3c64a5794ae279a5e9c9d710a2106c2724bd18b56111a5e7c859144929a61968a688a9b22542a64bcd82a209f25dcc2251771223e35285c9111d075e11b81d68b3325fc2cc4bcb86422eaa5e4c14503092f1e24585ce8a6f02d4166446588ca14da5e2c8671506068a5e1c6fb0b352f06117858a96f7221c5bd4a7d93ce277c52bc96d13ce244452b4a3187860cfa286c51314fa1432513c85108360fba447c68b14610e564f389110aae223c1ca494f8b92289a0cfc19f03090ec6112821f14a50d8e2de894e833b06744fa4231876208c41b14a538d1612a41f3441f94a6107a439c5bd10e52efe117837e977b17cc4fb460b861a182a5ddc5af0d4a09ea5dcc15104792ede4828b36951f38ac29845fb8bf6180c54789e08f8f09b43e3455d93ce157447785cc966723a44758b32976b10a402d850a976725b45c041df93c20eb40ef4bb18d062ae42ee4baf98a627cc591446f8a7a11bc57a41f38d4a07ca5d6c32d1365153e2b2854e97570d9c21f4ae585f62b925d4c9df13ae2db4077830c96fb31246298b7d13bd2e9e44986ce8b2f177453e8596974b31fc14e4ba3878a27a2543c11f109e2dd2470c8e5150e23825adc9e113062d6a5b4c69b16d12e864eb84170a3617c25b6c9d709662db2362c6c513c12e7e34f8604973b12242ff48c98d4a232255ec4170be12a965528abc88d709d42354b9b9a96198a5ccc54b0ae2277a5cbc3e3020209f25c9c0c7044e28b25c8cd290a5215aa16ec2e71449) (q (ReplayFast.packedGroup 6 0x218c4f48625106a1afc04689e313ba246c48f899313320f0c38a86ed12f2069c5c980c70fb6277c39786f70efe1de43aa8273186e27845a284890d461fdc06883ed07051bde48f86f701cd1cbe4f183c30e2a1bb443189790f560cd42eb87810def0c2c1c58c0713cd1afe4ee871510c6109c0f5c9e3078603540f586f713ae276c51c8825105e2784112848911a918962c389e30f56218c2ec89e907861c5441b84c713ba1a444ef8b5513cd17664f4884313ae207c2c385d90e561dfc4ef8bff186917664ee88630dda278c05d85d707861c544bc87ab0d2217641b3830b129221fc3d745d98ee6109a2ebc71504da1dcc213458793ce267c3d58979110a26c44ef44f382a2053c279457793b61bec2ca449d93d20d8418a834288ab16f434286be87b70bc453e89da85e727a418c843e85970a2424a4245923a091214cc26305e109962308b5e848b21dc1ed418793ba0d8448c4181982a1d1a08dc1b1036609c206ac70b0e0502a64f2806b00e20c443cc85d6813b01cc0388a4e8057279c304832107160c7c1c483bb016a1e6408d802b0e1a1a740dc81a503060e544ed826507d202a44cd8995013a279c36d895f1296021403f8b0713be0704424855901a902760c085ce80571e640158709013906062458a9881ab19f433c40a98db61e8204ec79906420c7c05a89e712be0e2c1c483bb14ba14dc165857710e2021404e85cf09160db204ec9790139029e45f88b7073102763cc8321063e02d452e89e70db6257c1dd83890a6e0bcc22a82e7015218244f3895f0db60c543cc8321063e02d452e83bb071214dc17984550bb21e940c082cb10e21274053811b12960e2c4ed826507d2239c4aa8429132a266c3fe83110532091404e86a10c8a143a054c9110e7e0fba053c11b0f320c8418f80b513ce257c1c58389077602a4053879901521c2401540a794ba14dc165857710e21e94042836d0916029c2e7818303020e544ed8a0513b902a608d879906420c7c05a89e712be0e2c1c4860907761c3434e81b90c4e060c1ca89db04ca035441e89b70152278206ac3bb07160c8418f80b502361a740dc826d0f32279c386860904ea189c0c1839513b6099418a89791b4a0fa469482631a2a38ac36d895f093238246f980d50bb20c741e9818710a5046e190831f016a0e2c1c481a70982046c2e7848b06da21ba08dc1a709821e64190831f016a279c36d895f071218241dd808500fe277c58385770c4a283c24d82cd0f7e1c34213811b07ab0c7419a40db81e2036c28642d781ea1b02015c321063e02d44f386db07160e2430483bb0e5e276c132802b0f42161c438838907160c8418f80b507aa279c1dd872f13b6099416b82f305c62c1c04285cf09160db23d0c9b304d100ae1c4838b06420c7c05a83d513ce0eec39789db04ca0b5c17982e3160e02142e7802b133e132c4328836805700ac438838907160c8418f80b50b9e122c1b642d785ae0b32397ca5713bd0b5e16b84cb0f410f56190831f016a279c36d895f07160e2430483bb0302069c3cc83d505ce0b8c17989e70db6257c3048455102a0b8c17989e70db6257c22a873f13ce0bcc17186db12be1154190831f0c12276c39789dc902b1d145c789de87ab1e844f1826513b6113c1ea8815093d1e86166899f034a09a239fc9e71222106449c472f830202d4473842905ce0bcc4f386db04de21bc39f872f06690b5e16682d7133e1e8213fc87104fe0e62501c20f0d0a113a374c6e913cd03564af80d484ab095461180b1134a2ff45fd8a3518490d4634c83508e7f1cfc5014035806a275a59fcb3f13cd2f265e489dc96832d044ef4b819702279a115c29b04551fe63fc89d68b630bec43886ed07310a6e14d85b094d301745344bc185362f9a5d5cbab13d12eb60338bac89df28a4277401b8e121c3400d82ca8c3f2fe44f3417782ee187a2a6c5d10a992efe5df89dc974f2f744ee41a5910e06925c5c88717dd28c651889e8970f2f2c4f44ab597822772529ca5313c50bc655a89e883a70bc40e9494b9716279a40bc81713cd11a623489e48237046c4f247d5970e27a2302c9511552252a148c29118010d061a089e888572784215860484df09bc3ea45978b2e278a3d2c7a5174d126e175849a83db07b46c74b638776098c5b1401b877627a200bc01b002e067a189c2250d4a076a0bcc313041e05e261bc9e31072220a4dac55513691ba61f488851521116e22d86e88aa7154c5234c3593ce22144b0874a9867247c21f4c31910a254a2bcc9df157225842bc487d930621f20e3c1c70b21255e4ad8956985f1c345f94bb193c61bec5d84c2789a6309a51cc9e3078628e2616c69d14b930ae3bf8446985301cc6104631820218c2170c2e105b206521dbc72f063a1cac06e42a587f60a920f6cd91057207b217cc3b705f20b52613c7e50fd2144a610c4d3034611fc28948f5878623d260fc5bd12c2254260ec3c31342230260dc9df12c21b522bac57513bd014e02983549563276c2aa8932809727740c08ab100aa05ac226403593ca0b8c03f8c1b01ca0aa401a804a98372794171807f0549305e3c781a2982b299c3a14c13833626ba607c4810fd915d62338574979311e40c68053179117c634285f10626105c606c4670d81302e0a8823c955f279c2b089610259261e4cf87ab129f) (ReplayFast.packedGroup 6 0x2b8c35088e9048a1bb4437847f07da1fb23bbc1a309f22cc2370c0bb13ae008c4ee87df0b8a279c0a6897903ee07c40738aa715c6221432d886f0dda09145f982db11d619043508775079e256c1ae41f1804627743ef886f0176275c4f486e113c217140fb81f1098a1c344f881bb029226fc32a89790dda21bc4eb877700e614646108b5f084e03ac1ec8bde8eef21bc4ff86f08cab10943bb414d804627743ef886f0176275c4f486e113c217140fb81f503e213141d983610e1a27c41a1814d13a21a642b189bf030e05844ed846f083619542c984a50b560e0c2148a62949f03c43f649fd93be27945d48a7e8ffb1a14516413182620602370c7fd03e213144be86e1018e239c4ee86a5091210a4279823d06c227a2372c6d7030111be23789da8dc3279c37088848b0f27f42c346e1956e1b844be87fd03e2131406389c302a2293c37288e10fd2239a55bc9e711da293a04cc0990ee92ac60cd88768dc31b84527c5c50176031c5a989d68dc325f4370807300de279c0f884c5018e239c21489e906fe25dc44288ed149d2a9e44289fa936f27a41af89b688af27a413684569533219443e49ff81ce1fa43868382936f09b421f485f8d0a1e72422c1a30f82120430847fd8b5e277a2e3c9e10d4a122442245c593d21ff44f089e703e2131406388e70852109c42f85c513fe000434b88990ace171a42fc9e109121a944c188448b8f278447785c713061b2c4db81828ffb1ff405d89d68ffb217c54c802303ee07d40f889dd076627a40c383610ffa0d0c34c80cb0d3a05342b189bf02c2276c20d8592953307dc011810393ce23bc038806d12f222144bb82db020620a44b8482d8ade20b2546c7270aed1ff60cd85a313b5123e0c1848f0ff929e66c782b11b21293e47281510fd128e621481510f3d28d65fd816f17f9008e01189de90bf2a2c4f347f98dae068a28fc51f10be14423f4c429123e08f22e6c5a7150a1732011c0230b79167e2b0859e8047008c05d89d68e07182454844a18dca309a198cc491681008e011860913ce07dc26280cd0196031c4f489a1098225844bc8605129a196c4ca899b0662146428d87e5067e247c2504331818e268405d81f703e21314381897913ce258434286090fd20cc434c8b050ff223b457147f98d32279c2d388df02a21b5c55384d48fd30cfc3fc891f08ce12823f2c6990e951c0e3f487e50a21128643784a105b5008e01189e88093302c50640238672008c024870d0c12279c0f884c501961a5c26081bb006e08f44b0897908521984219870307b128ce6a58b4c945f2fc46c8456d8a36105c27441e583ca15b44e64a2d88ce2d7a508c91f068528064ed86fb126724442b0893293a310a444c41a1834227d24dbc6eb11bd014e4ee819700a526ce4f085c91385264e4ed85831561151e23084bc88df106c2ca422b817a31242a0811f08de2df44ef85470456079c4e68005033d262e4388489146525fe12e89dd06ce10fa4a9c6ed12fe247447245c7890a278435289830b8e21124a5c9df0d0611924a4cacd10c61daa084c103021124e654b87408213042427f492d8ac215da48cc3bb093904e63b581390ee524564ee8055177d239e43781f28083099c02048d593ae1d6c349846d14f22f4a20fc915083d22fe3cc85b713c9160655b89d11225156e2ad85808fef12043ff87f6916f073438281e115dd21fe4f48271087d21de4ee818d1422063a430c92913c9214e2e48a008baf1eac2eb4849835a20f64ef8c49161120de0c186e70bf120d62c8800303d920ce2d38699067d20a634c891f068520961b289dc902b1e9c18e47fd93b22e2a3e4c9e118be15c456f47af861a2d2a3d2c69512c21812043c07d010e173a3d0c27514091e5e38684528d631a643cb45d992221762336c0050d65199654b874486cb19b41de84c50cca06b435889d709510d6e1ad836513e90b6617b82d905a51e764ef84671315199625f84bb0cca2d6c0c189e70f3a1c34368862e8f3b131433689e1098612fc25d866516b612a44eb886f03061bac1de8a590f3a27923bbc77f06691cfe19082928cdb279c44286650cda277c4b086048e5f1dfc419471593d209b422b46618cd6198430246f79be636243398bf50f91181e6b78d890ce618b433f8bf70c0d18961c88ab30c491afe195823c8c4b089443089e08bb320a44f345d792f2254c54689488b0f05443cf430b839607ae5b28d9a81a327740a88567162e08f2040c9dd10c6161c3128835010227a438a81eb084d0206040858713c6218c4f483c30e2a1bb404687770ed61dfc136830b00e2034419f8699186a277a185c081011a218c38a86ed0eee1de43bf8bff03450346376876b06ce2772040c625106a264c4cc858713c6218c2ec89e9078625e40d3891f13ba1afc040808d01a2175c16480bb0196039c399830b0982268434c89e70dee279c4eb8979035e24b439f89e112d6083c5d080dd0d8225c44bb85a702061b5c61046f7865e25844ef45d781a2161c3d5886313d2189441a86bf011a278c4ee899313320f0c4bc86f7011a278c1e186ed10c6069c13985d7186e278408e84890fee142c0788225063a1874516872e8def1a4437b473f914e28bc2fa84488def25e439f89e10912142c11286f707211cfe4ee8ab30def1bdc4ef472f8ace180a068c5870f56))) (q (q (ReplayFast.packedGroup 6 0xf4a155c70d04c60c7452489e5054e024c1e942a787fe1ee4428869913ae00ac508424b907a2214153883d04da0acc386831d066a092c21242a793ca257c3cc8979086509364bc8c0884970c741e98263063a2a740d1824109061b5c00286c1002209d41838885123e2774214827314921c34125891f13ba10a4386824d0dae1b040dc83cb084e18bc0c1424d93c2087c11e815112f225da125cc8b0266276c2df897b079625dc0a8818b0d6601f4191870d049a092c15382ab09ae0bac4a2874500ee0f62191c32506462844414816b02ce226c0c082eb01c116fe60882550016088c62c863b13ba359c1368e2b0852098c2948d291a2a292438689e118c2263c40e864b167608bc32e869b171210bc69a842703aa2be42df8b231ace14a468a8d1d1a622cd46b78d4b15ee395437b8da50c5e1ba240ec91f047a05444bc89768267244440e818105d6275c03f8a51026520f60dc801104da0acc38689dd063a0cd413982751492278c4f88c37084a109c4f386c103461b5c4f0870d079618bc0c1455392221f2a159c70d04da0c741598553107a291c4f3886887ff19941ff486993be2582430c2a9054e0bac1fd8744907b1c34136831d066a10940d189e7107a0c7413a89dd06c21c34136855313ce1b5c564869914920d0c5118335037218bc4ef85590306109a41eca8513bd154e46888cb0ee90ace46288bd0ee905de4f08177173e0f3a157c8ef0aa5007e15982af0329007602d83f28033007c00e801906c2051a10ac9d7096e0852267c8cf099d1bce4f385590de520be14884c08fff276c03180571222104c2bb43c785420f1c14b46df93d2098c36f47c38d320d3c4f389db0d261f0a3fcc07513191f264ee805b0f3d134613684d089fb277c34984fc8b3320e45b04459923a1aa44ce859886b30d6422c44c993c20eb426447bf87da1b023cec26b13c91df64be8b9c8cb322144f3464d93c60f0c417461d8fea2cea0a2c14513b900f63418685007a276a29bc9df12d222d223ac7ff17bd0d0617587be850727a41e48a5b0681086621482830731081610c8204821b279c555810d0ff2169a174cae113cd071e0e381ec83d328bc6c741e38dda27120e2cc6118d106fe171853682af193432c87111a6901460288b8903aa28f457c87c880a301445ba811f147a2be43e4405184461f2457c811f16e62c2441e89dd00a227cc4ed81af038a055c1118b0913be312462989f90d3a27a20abca05037e004c4ef877d13be1a1425486a502ae2fcc384884313ce1e7454888b512c1071611187c915f2047c5b98051161227744ed89df0efa071457789e8838b02bc50287c510c1055e4f4826108e9014658589df044628cc0f389e1035a322c59189df189206c40d9861d13b627741118af9045e28cc629811f038a2dcc02881ad036606c44ee8c4918a608bc02d815706ce27a2028c051140a01543868157031e247c0cb81e5084a2f62028c9e10362078c43489e113be27741118a3313e607a4214805103ca0ba4386877f06690ba65438ab683d3276c30e89e1035a06cc0d889df13ba322c5918c490446314c0e28a33045e055c0c7819703ca109454341e38526078c38f89e883c727844ee8223146607a40f189f3015e27a455b83bb144a0b44174835a9617088c3e4487f93d20d9c43f4a87923e1c245ec42e5823e0b9230ec61d13bd145e244886f0a2d187630e89e90776114c4ee461d8c3a278438f89e88c3b18743be89dd13d2114c1118aee8efb0f0451d8a868c3b28f457c87c888eb27a41a7884b067a0f0458f41778efa1dec0bb84750c392c260078015037d2bbe1398275037d2b7e38683d4956f27a41dd843e95230c74590889a93e7276c01c89f3001a277411187c915f2075408f8b8916e6281434e89e8935727740a789aa94ab279c36b88ed0b9928ce4f08c61035a31246458bae9273287c3bf8417127127ce4f4831f044606fa424c43d0be120f64f18c8d10922c8a0dfc23916a21ae441e41bd98322cda0abc23d19162c8c0e2803b047a07240a981bd02ae06fa0e2c9e118c207144f949ff96760a744248c8a93e731d44f945cd8b9a279a4fcc1b7036627e45a847c993be31245be8b230f9206b464549d1923e10fa4dfc8851521240e0638a2b13bd23fe376891d0ed9100e4eb84d308051dde52a89e68dbf27a41e189268d9b2c3c4f145f98dbe1b342fc46e198da320a35fc8ff120627da35acd290a522cf2346c9e909821f7a2e9c06b0ba5148e68a869b0a4513c623684f081ef03dc4ee4021944600841bf464f93be16f458d46418d1a26541ae45d380da2c2a1e4c3c913d1171626987fc8a4737cc69485291a6a1974519450f864e1afa1e4c36704ba0bc2195c25d07910c4e304891f064e23920fbc60902a20cac46f41f18d8223820bfc17f0a462cca0a6c50f0a26122c1894145828a064c43b40f7829606340b085d2811f052435a81610319008e06385c50046279c0fb84c50176275c437814d110a25e40f880e7154e0b6c1298ae30c9e190432d86e10eee26a4047802313ba1f7c0fb81f101ce1bb443784250731023e610808f07b203dc50447778176275c01189dd0fbe17144f3814d12f207dc0f880e7154e2b8c350888505b60914376886f12b610143bb89e7029a221401181f703e2039c16d895b0176275c2e28979154e) (ReplayFast.packedGroup 6 0x1d464f386d71371067e2a5819f0a291d164ee805b044e00ea39dcb890a4214ea37bcb37120a0752378cb4313ad150628a89050a811ba64ee82270f9113260d884c88d9f015c5668ae887f3276c48883f88d9315144c745f38be6203440481a287f3104c1fc432797e60c9c540469b920e1b22336c41b10861d02331cc69174907560ea8af518222daa327c63713c9070629e857b03822fea31bc6db12da2a9453f43898c6e0e2211fc53f0a8a18ec0f2823e8093222402440b3870202ca322cd4d15ed18766a68b388bf3353433145f19a962ce22ecca131a6d055e34d8156853b320414e45d199022c8a12ac25518ad166612a8c588017095400540b18162315a2a2c0b118b114fe058800a817b02f429f4541817a150229ec0bd18a9047e08f853c8907047c2a241d583aa14f2047c08f13b9107e2f889d686db244424140d394520db2014ca4901a5009e0138028866317e40c1429b85360cc2155c41f13cd004e00982aa801b00342cc45cb959a20da235ca4908d50ffe1ff89e2855f2224157435986b227a22dfc9c713b9007600e89dc8b670f0c481432b865627a22d3c9fd13ad168648c89e88aab1ff44eb44ef85f6262a26ec9690b41136e3d588be89b317644f34299853227a2267c5cb14d1132e27789e8861b018c1864219923e086200cc01913b9131e26789d684ff247c13f41a58e0e069224bc06d0ff1120e2b086c10db625b445944118e12248a1ffc4b313790fe64ed868312590f4e4428bea872b0f340c1438f8f6616ca1c4c63b071108fe59d823e8713187411f438183aa15120f3c315118107964f08c5f0ae21b8200bc1e7002e2a0c0f243738b5e01942c1855514d1081e4288411040d0db648f843f13e227a21b5c5691536277214ac3f905290b9e48f836107250b3e13682ce802300444eb84a8800f1fc40034269879e27dc48d877481a71c7c44540838022275c254407b81322202008c01113d20dac4cf807b0376131461689e5072a0e3a03dc36b1282279c37689e912f221bc3f5882301a601ec386826d1716060c04183350efe1de415e89de80f71bb44bc836b128221bc3f580d310460db44cf86450cce24bc4f3888513d20eec2628a5913ca01ec173826901ce2914369879b0b4e25bc1b9809f014a2b4426c437386e61db45d589dc80f7279c09086db120e060c3cd807b10e90dce04b80930faa13621b6c86f13d21a641b5899f07760044262837312f20dac4a089e9125e277419086ed10461a641dd8a11092e30bc48c81030fa20db21b9cc2d0d3a2794015833c86db02640d1436b93ce22144bc836b0f3226ec4ef436b93ca279c4f48011098a0dac0dd85d1185a2d544ef436b93ce0dac3d88a4486d722144bc89b113bd0a565cc887884d30e041c482cc80230dcc1e984c504d21c3400889e5052a133443889e900560ffc4f287990ba22d6c0d9836d0916173c042836b0f3a10fa1ffc2690372241a134c4bf002227943cc81b913ce2dec1348183072a0e3a134c79916f609a21b9c1b909960cb400889e50f32267c4bc89bb13bd00461e984c500221c343848a588023130c1e984c510de25e425f848303720cb4006801113d22d6443786ed0f8a06cc11d848b06e61fac3f683f507d224c44f383ff13be03d407585591779120e4f089b3091210762b483f487ff279c15780770de10f4e1dd89e8871f1914087436b936a277a06cc0d90d8105fe0bf8404864b27a41b082f086471e644be8432861b01a41ec8bac83d7359c30781ea85d702dc1c742bd93ce25844428c3503462a5c50742ab93ae02d45e34121910e189c09086ce85531bb40dd856313be0aa438682ab0d320eec1368a1114ae15f4135830d15d50aae4ef896d0db61dda154c9df12da158c36d877707762fca04cc0990ed503764eb841b01b90a9e4f085af0d4a0732125ce1b11e238720e0c85b13b906564ee8195135d061626384b7072105ee1dd8315073504ce4ee805b06d626aa044c75113d101f63d9894e80ef092c41e826d05661c3418e833500ee05ec3cc89e480ef092c14a826d153a247c159870d04c6277418e83350852292415582eb030a0bac155870d04c60694442829503722a74214831d149201dc049818303461b0400282410dae0f2c24189e1026606cc4ed83690d6601f404485cf057a0aa45288379064506161e989e112f60614386826d066a10920c2c1a30aa61f2c4bb80050482276c34c815109062844192818a82f7277414a8931128e05ec131831d14921c340e089dd052a24c44a3817b128224dc4428a9d123e10a4131831d0e1a06cc1b482a70126068c3608977000a090436b8151090608f409989db002209cc0cb8193030a02242e785a7148e131405a8ad50d321cec2b189d709b613740bc42a784c60c74524870d054e0f4a0e0c9e1038201dc04986c107960f620e0c2a7084a2a74131831d14921c340d187cb048220a4241837910c105ee48d891d0852098c386808500fa01fc5ed89df13ae276c3278685038216fc4ed831d0c26186418183ff1522024c20e8699034619b40bd45bf93c20da435980050346108c1ec4029810a01fc01481c113be280c4eb43d38852109414a8a9d04c60c74524870d0346154c3e580050482276c34c848314220da4192c3790d6601f443043239052169a175c70d04c60c7452482a70126)) (q (ReplayFast.packedGroup 6 0x7ee3e08958839f0c4c19f41cb824e2b8a0e2c8cd08c5042608480df034505b61ed89e882cb00fc417415d81be1f920adc21f0046080a08bc5bd133e2d52081c57b0bb5004600885bc811b05744ba4011811a00445d189790bda279a046c011077627a2008c08d0022194c4bc85ed13cd02364f48225085202341bf89e10d4903e634c89190242279a046c0110ca203e442884f1011a279c4b6811481f3279408180f8822b03bc10687ae81f327a44f383210c12004404686510ca61a144c6889d12c203e41578101148e094c0b28767022e05b434e807708ce177a081c01113d2279c4b089e70dda0234329868512f2227408181bb01f2040446e876713a21a743808076802300444f2863713cd01261368860802310a423789e713d2004408a8609044a25e44b0898d1b4a216c6bd8c110016248c1c08c190dee166431d86850dda143c7158049123e0d9c19c831311ba27ec4778151031e064c0cd883511962ff45b5857b15b607140ad865b132a043c21e8c8b1ace2cec162816d1caa302429187b505be2904350850312890716342894f17ae0fdc3e688c5181a0f42024c9e71c5610a42378011022a089428786ed0c1225e44c68da510b635ec608800b12460e0460c86f70b3218ec342823d1772012401d8355053207dc46d81970336345447787670ed207b44658bfd16d615ec56d864b038a196c0878c8b1ace2cec2918e55128210e421241c58dda182446d816513d20894342894f0bba307c44e8117063e069c2118b7f0aaa25da0b6c8e911d60a2418f8321037e107c18186a0802312cc257865700210456112842913ce27a44bc8961110a04541b0889908a20dfc1a180490d3a1c344f08699037218bc5828a550306108c0d187c1090217ea08ac46f13ce1f5468a8e2b09321bb4112842913d225e44b08df3131a369442d85291af6304400589230702306437b85990c761a14704810302da196c64583eb022a247c1b388dd1a52054432e818f0326066c41a88cb17fa043c5b58d670af610bc56d8669167618b455f867f16ce361c6ce8a171392384c7118531039e0a8459583011c3e383c6fe81cb1b32360c6b78b351a6234745b8879b0c02071208acd151822002c2cc863b0cb6322c1f5815b13ce25840818e2b110a1bb4112842913d225e44c68da51af6248c3428bb9087e0d0c024803b06aa112446d870d04da1a640b7883511d623a43b387530c5e2ff4087818116d6359c451857b15b62cec2918e55128210e441184231522060c1818461022a17a20b6c46f13ce27a44b08103110a1bb4112842912f21a144a785dd183e2f5c0fd891f11ba23940a8818f02da059c35d416d844a1f7c3428749067a09cc13a8b7f15b21dd40b6849b066507ee2ee843f06860d54139827502ce07ea199c117083d0c3648f816706660cec1d78ac113c2231449641fb847207ea008c0110f49099604a8685015e163c462826503761cd4186818292b314040d14619966a18721aec685132a25741ae45f3909a1dec3a0446f88de276c48889e688e71cac24d877488df264c2378653011a22744f3446f8d0a11bc4f3413f8dda09a44ac86190be611cc09f8c0f0345263625b899f1101262e4b385f28d77253c2ee86bb147d24664f386db1765045e08b8918930b173426b82a492df02d45ac494f898a008c2ee48d18952253a2edcc6118d2234414e43a987520bfc0eb425b85be096c2ed49559b1e0adc6c8401794c2005c3cd46459a3a19124a7cbcf09cd251e213860a8aa325842d6812d1411071e608800b0b3218ec1f5865d085e19a431689e10d920dfc59d8e09157e12642a841a19b1e36440e382b70562068243ac57b10e9251621287bf88521bb421383a107b2012448f82db11d21efa49bc56915e5234e28086c085af208c46940d981b20b5a45fc095117d24c637688dd12f124b641e81f08127025c049859287b70d9c1ed49238a122e2244ec9611139246647488eb087a0c0c26e46458bb21912481c9e71222300c61a48f198c231a44f08ba5053a005c468cc490a29181e6b3860688df11bc4ed46018c0217f446e48cf93d20c54204446f8ac211ba278c095012613c22a8c67f16ce1542465c56109c9231604a8abc8cdb244433648c18abe291a45fc093061d09861308ad08bdb221460f45eb8bd617b43e086e311b922ce4448a0c88832224220407580da01c403a82bc913732340118c8a910f1c1c31748818f56104243ec79912a921e618a8b2513cd16e614482df0b7115466c389cb0aa121d6634879a84cb1a14132486983ca312c3fa486193d20d9c21f485f93d209b45c344f18d0a13c241ec85f13bd1bae0c189d90dd626b241bc4c50599003e00786b9027917162e289d6903b21bc43e406980d2279a208c843082120362a58017088501a60338069120e18ba353c6a7163d0e4611286a507211ff63528a4a84df29f413789da8c5f1b4431747f990a22c1a16ec26305b91f461dd87548f932e6c38885f88c8b2d9c32287118e2234c2012c921004a298a2d1c9e70ac225a448787768ab71b040d185a30ab517ee2ff8bb90bf51d862b089e688df276c488846e8eab27a434e84528e8f1d843aa8746823f047c57a8c1105c91ee64f180c7044e0e423cdcc4913be29842e8857118c2145216bc9850f360b5c3f640d981b21e6e4c283ad11c9) (ReplayFast.packedGroup 6 0x1a0c2b0894b01be065a1b7c9e906da00d40d881b30fa10db61b682a713c200d4212838b12c222144bd8b010fca28421b6c9e1091229ac35289e9006a06bc22982a708020aca199cbb7023d0c3621f8a810c122952152cd150c42152430e4229908213720f5c47b08ba0a7a0b6c9e904ba05b20e7c1cf067906461b0819082fb388c0f5817c806b00d44f440c99176291a01ac425006a21bc09086ed12da251c15780c906221b0423f89790fd9071633e85e8832f1b2c1b640b78d0624442cf4035816e071401a89d7054a1094213886f0dda188c48f897911ba16f40418885048a239416b86c107b2250423f81010d56165c11486870f7d02de4ed86831222158404987ff0dda21bc2b089110d0602da070c3a5073500d601a89db0d0624442b08093120502de4b089790eee1b4455c85790aa21b2c24280b70fd500d6152842908f2065c0c989d70256279414480e1063e0c8426080b5006a0de2070c47913ae279409580e0854b278443785af084e2d6c24483f4827b262c1e740e193ae0b8c21f857d04e6059c0b0816b027a0382132c477097a068c04282a50ab9071e34c849c838b071436d89e906c2127434c8315087e1c344b68885093e189c2ac8946838b27944b089e90b7a0c541b089d7085222140e5849d087e04ac0e38273038a27820e5c9db0d0624442b08093148e04b450441c793d20c541b089d70852127421f812b04e6071424e869912fa16f40e341c588f2275c171816102d6059c0e241c78d4a10943db8c34838b1bd407041a584da125209aca47025a2822095c2750d790426214891f0479041636a8a9081f304140d140ef800a042407784b3095e03e424e40ef8212004400288cf10a213c409a85bd02121e644b1885109e211b434280ef025504d64f085af130618dc3d38453093a1c3434c83748213042400889e10b5e260c3d38637000a27a422982b314d504264f280ef800a0a24008842913d20d8418a843f005215f426b869913ce2c144428a55177e2b8a076c97915290346260869d0d79001600289e7024203bc4a340c993ce22243794097910a0f64126409593c225ec45b408b885205440c5408788e21e6a03dc74d15021d2a03bc843068100160028ba300ee25e42f689e680ef00141dd89e8800b00141e6400798321bda002c0110d0a279c37680050b7a25844bc8885086625443d889951336001c04a80970d0a00444f380050b7a22144bc896108661ec44f48a01000e25444cd89951c561ed472a86ed0a52176c6d28d7b1ace2794214822f039637cc064822f13d228044cd8995110a16f43428429123e1d9c3a9875f0fd22ad414c8151089210f4043807b00ee1a7203dca2500f612cc04540c991ca237421e81510c6217742df80c9033634a418283331a2a2ff411189a501a220944c88c8b0ad2071a068c68501921bb44f4807b04f62894418886f04e609d43ba86c315b1025e4f087a701a225e400885bd0f4e278450088850d0a247c3af8299012e11241e581510c621fa4113899104f5034646e8b010ad2108c1ec40979236278445d86c1085624e442687f0812b1bb457184a90ef209044fd88090fba246c0e2408b8cce2002043c89f1146060203dc85905c6107a03bc70100ed001e4428979085201b403888ef12ee0b6c2b28631123e2644068827a800b16f44f380050d96109a002c4a90d76001400889e113061e9c18e89e700f6243448486ed010e00144f3807b13c21aec00889830f4e0c744f4890d121227942ed85fb0dda1a145b18007084a068c36081f10482282c4a981f710061fa436282270fba1942043cae305762c642448241123a04d43624007921a2a5c48486990dda20a43a4877511c207c41b7885d10da23ac04a8097000e0c0a002c4a913ce01ec48689090d761bb4008868501da04244f389e901da0c8418f807b1222276c34c89e50bb61aec14484290b1e022c00281a506d21ccc359871f010e1a720d2c8ed05b5042657188ed0ef209044a98809119a118c3ee87e3034a27ec50581f70c6204243f441cb8852162441a4109843e09ea045c58f05121a1404540ed93ce01ec48889e913b62a5c34c801113ca176c35d85fb05121bb4342896117e620a43a487d504e624c44bc89fb0396239444f81090846287c239826480f71aec4f285db13ce27a40088a5515c62d8c07685db13ce279435d80110bf612a40088a5515c60a244f4868500f60c7c190858f011501ee4f4896100222954571822f0e0a0a243768685085225e4034807b12c210a448f876701ce162c34e8077052201ac1e8407b84a605442ee8631047a0f9c33d80c90c4625041e8830d118a1d2424d807a81db27844c187a70346105c21185c50ebe03b22e2c9e113061e9c18e8a91030217cc42b86d1030615a42158613121503b649b89068117171438f869d0522022c2e78085117e2d7c07681d88b8b163c1448685037e0ebc46281a30b891c1650087070c5d17ee14489e906ce09b442f85fb15022b9452a8ae28d77279c477855f148e2582328c27b034a18c231bc9e113061c12199c685066517ee18f886087a329541e884670e95177e03985c48bbb10a40a8818e8bb7279c08b4503923e0d9c3ba446f8f5206921edc70f0f522fba19dc08507a10cce37d88ca860301b4038874a855306b40ad420d98c221d2101c2a90279))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c2b087ff06e6025a072c419135d00a616582e3006608bc148828910de121c01482550dda0e6439680e50f42130401740e585960b8c14480e5090e21bc4ed8961020900be0738a110e3e023c34e402985960b8c14480e5090e21bc01980af06c20c541d4814f12c204144ed802f00520b2c171828910de03942438961020a03a44ed402985a20b34014839d032903a6017836107520c541448033052202bc228849d0eaa00a41398349001e0e740b881730f56263407441058b5e1a0c2b08911020a13fc07a850706690396165828910de00cc1318b6302ca05dc13180e516c505de12a89830dda12fc4ed8b4902ee1cb421f403393c200cc15383bb00690b3e3858383063a0fb2153c9e1125200cc4f089e5054e09b416586a5059e27844f282a70976115c4c342cf84aa00d42ae83d4859709b417182cf0596261a153c9e5006627842d78983006a03bc43782a713c216bc019803501de279414482e310de121c19a85170d490a9e2a888e7054e171c2628adf14b912fe376826305ba0d3c39987090ed5121e3868709144905de41384871599039622989868067278429689e10d4a260c2c483c505c600cc13684bb04aa0f5405c81e10f6a08b416a403385c627844c185af02ee171c5ad86a509120a9c2c483c50dda21bc18d803313c21224376886f0636260c2d785c7054e16241e2836105661f343c4843e8067095445388e7098a199c25f83051062025c07280328a5b24a44f243d585c60a2452c82d5098a08b20bbc9e1125202bc4f089830b120f142d789e505c60b3c376817704aa0f544f08589078a279417182cf02ee095437680af0b5e0a24418886f0ee6145c35243d5817222144cd89950f6a20c4437877307321dfc3bd851707aa1a7c2248567027d145e4f089830c6e2052270c96712d209a20bbc589078a279405789e10b5e05dc05c87b50f9a21bc352842b93c2260c31b87a7056505de2c483c513ca0b8c16780af13c2260c2d7828916ba2964077883110de16c419a815911ae141c301842b090218fc159855f13c2141c2d7853709fe259c0bb44bb84da0d842d784bb062a26da25dc97d12c210fc3c486090b6e25320f0c4c5097612fc2db84e081cb278447384bb098a21bc244850d0d4a16bc3db81e107061dcc3e9852d0dce2c7407281bb00fe30b2270c695181104163eb84e1020900ce4ed89110ac21a0c28b80930066106c3e545178d4a0e0c2cd85650cce145a2c4c82b13c21bb454c40ef81de00ca09ec9830b5e1bb41178187177e066c2148615066a0e643bf87790a0e247445e88d7108a1a7c09e457990862a421eac8eb117605da1aac8630e120f520c5c18b06aa054411289128aef16f43d2456b8efe024c3b9441993b610643dd456593b61064390455d90ca1542243c4870fd5080e4c285ac836306c41014551898607ca2a4c5a30cf104de09b84f908fe1432278c08d03ed12f6376886305ea1c2439640a5814a164a24fcba3077617b224bcba30c091256212851b0a2d11de4f08c5f0ae2198a232cc11080e110c63a8c7702fa15ac31c8786842b275c41f821488bb279c36088c10639108e3b68aa30ee1103e2cd89d2881b1a641a14105907a0412020c055008110060ea857b18222daa1f6c40d0e850f6e5d2857111e10f462c2840e879f086c0c343a593ce221426c87290e360cd212ac00501e9065e2328bc3032d002e005863b189209521cdc321001d025646b809486ef3454694852916d10dd6271857e86df347435a436d88520dfa114c7250e5617320e9c997045100be1a681d2804300bc010412f93ce24442c18585025d0cce5d1829884df279c2b089610d0a24443ff8993025d099620285cc84c31cdc3c7424d82a20652123c99b0d4d08ae4eb84a900e2177a0e5c5f10e221872023cd29170a011a0e2cd1f1a621d720d9c29511f5046e08d829a82fb31dc24b8c7482372a0c11540f58066046c55485ed132a266c44289610b7a10942138a6b0dda0f642ac8a4711d21b0423f83a107da03ac07a81c4823700cc05c40d193d210a45df40b9910a093204ec5bd137d01463d987a4808f14a45b3403d82d2177201ac97b0bd900ce4f4836d006a00f408d8367036206cc0d789d7085221fc5408609070e0ddc18f84c1034e09bc4f281bf01a20b8c05a81cb13b600cc5428683008e024c1ed809d00ca15da01ec03506da109c21281b1036627a40d789d708520dd44f280510c120e1c1bb831f09821c7c06882e3016a06fc01989db008e00f42b089110b2a160c04ec91114aa276413286ea80a310a401a836d084a109c535837513ca06c40d989e9035e275c05c8429006a0db4212842718220dbc1ba8d6716ea120c62480b1035a322c60c8333071234a4294865d085e1fd44ff81b1036638ac4f4885b04c2345455f8b670e3e2fcc48189e5051234546f985291ace12647048d29189206b45fe80511a3a34c459a8d6f1b122fd433982bf0cfe359c6b789d713ca0b8c6f984991c1230442128c8b16ea30d404e8bff1b4a289450b8b8913920a5470988fb02f902e64ed86830ac2244438f8961051210fc27f877701be0fec36b81a30222011c39387190a061bbc12380b90065098613089e886eb06c40d989e9035e275c0cb89db01a206bc0cb89db0db625b44f4871f02562fcc35c877700021564305419792da) (q (ReplayFast.packedGroup 6 0x39542a141379caa18aa095ce550c51038e07189e6824f05744ef4121866e0ce413f8430820b13d410140fd8c1221e207ac4790315019e033869a8037006c4f1402f805e2772079c24713c5012602489e881df0ed41d440db8d26232a068c7f913c9015e02b83f8817f24044f1405d80ba1b3a006c0bf0019032605382c2817b12cc1e840b5924a27a2059c0a7017902be15789e680cb019426740a9974620c2053c11f0a7901e61458078813b026409381a280ff1a94254849480a304241c1403f9b1e36442c8880f0925002e00589e8806702cc59b402f829626ba014cd1506dd002e00583c5077616f44b088850c09002e00580290b7a1672015c72f0f9d00a6005803f0055004e3bf845c801700fc304800b006627946b382e3002609b41b380290026279401f831f064225bc08b4029817216f44b08979022e1ecc3d887b509b618140f0828505f213343c4889b133626546bd8e0904aa00a41ac82f1067e2a041a689ef005e05bc1408478805f2ff41118d1510e207cc6308b89070214fc31e83eb0d922cec0ab842f12c22c1442d81171b4a38ac72a8df3093210046348a610c8a361c5968d8f1b220ae441a82b5056e064c017402990e218244ed86fb1222276c2b086830c3e103c47488eb005100be10d8bc8805311fc292850c802701444f2803f002600a4214825501de027409583190f121f12014c00b17120e0429f805110b6304460c8b370a8a18ec29480131be61bb4694849913ca0b8c6b3803f002a029c715891f17fa0bc45b58d150af62b6c325865d085e00a4009803f13ca0c7c1908289037e045a014ce550172045c3da8da511ea0b340178c8b0f12239c59d8e09041a0ddc68e86b50c0d004e028800b10de279401f8033002603d412a80ef084e004425480970f1a258415782b2802721bc38686550dda182400a8335027224743bd877900fe1c3419a877b0caa09cc13a82e30c120c8438f84c1016a08ec245850d00261adc014401389c211742938519002501fe2de896112f20af4302847f01b6265428684e302fe190c292405180fe276c01f800b00a2029e33a89110ac21bb4304801501521bb400a891d0cea24442b0868313ca0b8c304831f06420a2401781bf03a611bc2bf83751572029c10180850bcd02a604b861f11761532053c86f11de04dc37f407f807e002c019805113b6244443785610dda1c34341856b0c120cd4054827304ea2794171860906421cfc38f84c1016a08ec03f848b040614340538a4f0d8102a605c84d90c5e1ecc546405181ea276c1e6826e807f012437680510dda22144bc89610b7a002c386862f007e002c437870d0caa1bb4442896101de0054414874b08fe036c1d0403f8bda265401f84a9148a199c07a8559141a032400a403f90de19543768979015203d412a801106c21e3401f40a98caa09144428961066a04e43bd84e308ba1bfc25280db0d420bf2028c0e7002a114412a403f881a30d2017c4c3106d00a629780128037266c35485e4802b21bc1cc400f90de1dca005c00b001e16f42ce400f801600ac019800f01de00543d0800b015e1bb40d880e7052616c4266801b10c621843b54015802a003c019800b0db61e844b680af0e1a09b407781210dda06c4017869d052606e445580850052295c00540298052103441484730e5a1e743ec84ec805321bc40b8919059e02a200ac7d5001f002c09089db0ac21a0c3ff8ab91222065a005c033045e02bc4f28d6705c635ec0148c61001e095400a885b0f4200bc72a80b90b7a258444281171c561ed42db86051b4a0b741668abb133626544188d1504e621c437687730d861cb43bf877909c6322c6088ba70a66273400581ed07d611742918b3b0dc216641118b370d06158460c850101a100562de89db0ac21a0c3ff8911001e09544f282e3015e00fc00a800f04aa27941718289034a121c43786ed0ee6276c48885610d0625843bb87270e4a13fc06f8396807f02e44df8097110a1ed42db80511576160c2a7883110e2166c01f40d196ea120a017c7a105c608bc148828909820694243886f0dda1dac396802e807f300c1c14015802a27940078255007e00cc14884c1097a2d8a00ac0b9137e1ed416e400f93ca0b8c019822f015e0d840a785bd01a21e840078961002a182418c87031446181418387c71576266c4ca883110e21bb407980e90d0a038a079c01301e626aa074c3350fd21dd2071c77f09c6117423381d8802b003c4f28015051a02e200ac9e505c6034400789b710de00cc228836106860d34386840d12c216f411a814f045e02bc44286ed022e2c14159860505a22aec4cd89951356061c0ca842901e605ac0b381d10ee6038c2338346801f279418a8033052203440a78029045e12743aa80e9002a003c2648b5d02c203f40c840d1820a2794068828d017103464f285bd020a276c488803301a226fc55d88850b6222f430f410593b6158434185bd005200cc117896101be13fc43786fd0e3e077c31a82b28053279417185af059600a44c3897d12c2041409f81050f4227940148987015e0d840b889e500520b2c4378033020a1c3401a8995027905c617987c4827f095401a86ed017222144cd89950f6a21bc55d84870ee609fc3bf877b0a0e1174038813f090219f434f83a10c221be40b2c151182504164f2802913b6) (ReplayFast.packedGroup 6 0x1ac42af89d2821327a4028801b0446277c1dd89dd0f2e053c4eb8685095208ac437836f00561154084833480a3277c03a89e713be014400d822300d20fe2200c9d701a20a244b080830dda16f43428023107a2b6419a849b0fb203e412082bc87f3275c4f08083071e1bb42de8685045621bc1b7840116b6241a028c9df044627844eb85bd0d0a279c4b088b513d2277c4ee801b0446279c1dd85a10d321e5c4f0897d0b7a0e8c4eb884f04561a94437848900fe00ac11384f300a10c46428879914421e4418843d58046081416c84b88747275c3428b5309520dbc372439d8db6359a0bdc39d074605ea111c9df00ea277c00d89dd13c60efc4f4822312d6083c4eb8883095a0dbc06680cb0982279c4b08885079a034c6178b3f14aa1c6438b84d3098d0dbe4eb8779063a134c51640d38dda21bc10f80e915ba052406941e793ba216c5b98483182206845c482b913ae14840e08c690a8217440148d291a2a35bc6b88d6707aa1192022c289019a032c26089dd043e0efc1b0818714c60094445804500be0e7c03082130422059c0af81e70dea27c2111c9df081a275c00d89dd13c60efc4f48b1306de36944f089df12fa34546468b73090630440d08b890a420ae40e08b711a3a34a42a281e516762afc01481cb1c5614a409e83eb0cba2e6c2da857118be279c6f983c50c5a0fe470482230932359c33f8d6f02ba285c5678e230db20ed46fe830b11f6152c6248382881b27842da897b14e6225a200c6550ee61b042138be087f3278c1df8b1313c2122443783610f2e1ac41fc806b00e61e9c47b8391177212b42148c2087f321bc18e8a910302299c36b87cb09a6109428984ad0c4907364eb851913c2275c23381cd044a0e445ca81fe81a3279423680d084cb01bc4f389d715c612a43c786a10d52215c38e884d0e2e0992189c6c103460c4c18643b9989211c200dc9df0036279c43983b887df295c4ed43b98036277c4eb88510f3211b44f38a1b0ff6258c36d85d513c60efc15e84170f1e0ee42568a0281f303e44eb402d82ba285a00dc9e913ba0d9c016826d13ca0a241dd89df13ae080c42f801b0f022a04304831f086e1a5c52a822b00ee1e3c15e401b93ae0eec4ee820306ce09b44f18685045616f421f86ab0036279c540860906f20d7403a8a55186a134c20b878f09d221341fd826481c30e7407043d793ba08bc02d86ed066d080e25684a9110503e620b87a30e9e1992016c9e913ca279c13683bb13be03e44f489e5005a277a07cc9db0ac224444ee836710be10fc18689e113060c7c4eb89db08361a4c13682890776213c244869700ee0e441eb891308ce05442b386e90806068c07c8871040500b61dd871504da0a244eb89dd06ce012442f833f061a0c7c4ee836713c2260c136884f09121a5c1c8891302a2159c37483ed089e059c04588a709aa21c4432802c87db12a400284d487c724cc4ed430b8c1e0c2a0aeca7502b90f166bd814a871b2f3c5484177893238245678e230cde268c316817707890dd64778afe847721bc4f084890dda1fb435285c913660e341ba8af1047503464f2879901a10f862ee839887ab0ac45fe43d182fa06221e7c9d70a422e245b98c5303a627721e2c6d91bfa0ed207cc31f06421a5c17e40dd93b624444eb841b01ba2e841f786c10dae03e422441238dae048c39e43b59c12126443d43a987c60f6422d439793c6281c1f0438396e62e2415c854086eb1df44f0419d9b1e364453c819d056e0f3a1b7c4ab11010d262548348868f146c1a3436b8a362cba163c647058d0d26352847c868f10946154339923e0e6219bc1f704790bf613683c308610be63528a5285bb02c409e42d784da0b4606382fb08610b3e0e582c685970bec2c78430858f052c0ca8233105a1f82161c0c70b710abe5b989d717120aba15ccb730e76275a0e2c1c51add09fe21e844882e737f40b9827f02720a8449d812a856b221416b42b18db6244451342af8a42095a153cdf303290a464d1818b9bfa05cc13f829103150a5e1bb8029052735bc11940a381460c3a148c4991c4506960bb81a484ff12640b842758a322d7a137c263049d091e6b382331ade14a459a42339af6052c6c1815d032905fe50b82ef02ee1e2c09c8e2302fe0f1a075c61701d608ca111c885044508ee244886f0ad20fd43858810847325f454a402b90de00aa111c9630b6a25ec43e421b82560f1a105c9e303522aca0d0c1a1023d024600589e9041627840de87ab001627a410589e11306122449489e5037a0a344f183bd158202ec235827304ea276c11c8b13089e16041c8836b13ce21bc488809107e9082e4f181ad1559024621384130a160244105420391b21f4c2c941e18a5217c2052c09f0149067e6b389e513462f946c78d910572183415a819f11f5069609c81a483bf19bc569819483ab052c30682bf14ee064a0dec6ed1039068648281bc833b0684001819c83a7075448280328017002c4f341d190de21541fa41918d1206420c5c139031506fe257838e836334a4294865c833b363c6c881ed056e0ac40ce41a5852e388c0bf41978cd21f840cac62d142e064e33f8acf032304e4711818b854205fe298812a82ef0b1c3404173858e38520b8c9c90d0105864e48e1482bb36246cf414b9b0e19c209fc53f0c7904f629f863a8273))) (q (ReplayFast.packedGroup 6 0x35c269813d1ace35ec56d81a307d62cec0ab842f01e2318463480f713b62fec00b8bc50886347432282c681f3022c44189dc81ef278c4ee821f1b4a323442d81451892021c41a8645032d03c64bc89e712c216d4244894d0f6a0b544388511023a1ab43518421080a2e0c1ec40e59be6279c6b8815d1b06285c0c589a317d20c2a03dc78f13d225ac1b3820f00f5022e71589e90c1236946f989e7191a278c0068d1516e6120c4eb89e118be15c42da813f07d608e46b3808b1a5214a432e842f01ca031c4d08b891c122774608852103a6126415c85450382079423b8b71052d039600689e10b6a279c4b0897d129a03864eb89e10b6a277458986250722109c13e856907b1022e00689e10b6a18244f3896112fa25343da89d70c9e27a44f1826d05ae122404584ad01ca277415180e110e2146c2128512811727a413687b30f62102c43889dd13c216d44f48367089e0e4419f827d114e18c4045816707c503964f4826d0f1e2774070c9e906ce2a040e6874a81af075c4eb40739a62091a033c9d708ce14643d38a7b16bd01164eb86850eb6043a006c9df001a01d2013c9d700d601cc56b400d93be00341e0804513d2019c497899f13362a4c4a0893f126a265408989d713ce020c013864f05121a144ee813101ae2774117864f05120384445849d06c2114c1e68235030e0e7c139801b17220b8407b858f05a5035e00286ed01f203942aa80f101ae1fba072c0e5144a039c42c80d105b504c64ef89d7008a00341e08223045621bc1d6814f038e1e5c098851b084a0532013c9e706fa0c54190831f0446163c4ee888713ae193c1448685000a08bc0138633075e0fc406884f70891009e4eb870d0d3a2b640dc8b61066a0214013849b16de139a089c045001a277c4f489dd13ae0f044f384570c9e0a2413684a9132a24fc4cd899f125e1a141b38b8702b210fc1bc831f15ca0fb4115817b0d42068c426840502260fec0a140e584e61c344ee822f063a2a443b7833514ce247c508849b0f96163c1cd8149011e158c07242238dda275c342886f06de2774002800f0732040438682058c12039a0bdc22b182d05661b3830c82870d9c41940d19092275a033c9e713be01140688067110e0fe2033c9e1001a0f04102828913d20c544be89df13ce25840bd8067008a16bc4eb868513ba12740e3836108a61e5c13983a301de267c49f838f0036221c1a683d50286277c4f080450b5e00344eb86530f4e04c403f414384f6089400880f714be163c0c182d9049a15ca033c0d1008a277c4f085af13ce00344eb8657095e12cc333806713be01144f085af001a195c1e08205051227a418a897d0f4e275c25689e713ba071c22887971522126c21540678d9602ac376851713ba26444838067000a1b443b783350302056448d885d0fce050c362420593be279c32789d681a301144ef89e713d2003410282890782275c254845713c2260c13685af13ae1a1435289dd000a0d9c116830d05460342102c9d70c9e277a09dc22b0055044e2b689d681a32e845a24045801a277c022893f128624bc4eb89e70abe291c089861b14da1782022c9d7001a0f044f4820513be088c4f389dd110612b44ed893f1222187c20d86930ac2164c09d896b01a2136449a8943125e278c3668177008a03741b788eb10ae1c5c09a86770ca9088e4eb89df13ce0344102800d078227a41118ac710de275c1e689e313ba25ac441821f0406083c02280cd01960dbc26086ed01a61d24386870b02ce039c1f083928447081400683c113ba278c0bb8882840b00344a081bd13c1075e23382748263279c36e81a30dae04c20bbc0cd01961a32006c9d70446277c006806913ce16f44b08a010f6626a2084c6fb01aa060a07cc3b7105230bc3b740f3871e0dcc028c6fb0306241c52f401b910e2802006c9df00ea279c084801b044627a44ef89dd0b7a25844d487b313ae03441448885010600141dd8101001a2a84243890710b2156426e8a47083e10f443688fe801b277c00d822313ba27a41dd810913ae0014041888500d216f44b089a90f6604046f988731ace34a42948d1516e6120c60881a10a8a04f402880f30d92192c32e842f18c238ac06884991c1226346d2885b0d0a075c4ef801b044627744f483bb0212275c0028083110a01a42de896113521ecc0808df310e6359c69485291a2a2dcc2418c110342151409e805101e61b24325865d085e38ac06884550dda26346d2885b0d0a0c8418f858f02422e9c41a817706420c7c2c782890dda2b6419a863309361f6434e80f904820cec00641779916123459d8bfd06ee0b9410680291ade057450b81771af6360a0ebc2650512038401182a9040a0b641048ad906b60cd42be887109720eac0eb42659916123459d8bfd06ee0b941e2820d0c5a00a433f8d6f02ba285c5678e230db20ed46fe830b11f616f44eb868518922b6428a876f066a152c48e891b105221741ae84de82031bb44eb8685045621bc1b78015066a247c3868265061a068a079c5bd12c226a44bc86ed0106275c00283bb0d0a03cc0118ad90802020c2de896113521ecc44289d701a225e43868907075e18cc05581010796137420f88ff04fd03ce44285bd13ae1a142f28b0301e618042fe891b11be23ac18184dd04fe107a084c9df0212279c038806d13ba) (q (ReplayFast.packedGroup 6 0x2dcc2418bfd023e151409e885b18220b942bd8adb0c9635ec6d2802513ae03046458b3b02ae03cc17d805b086225e46f980c50b9238ac024835900a20cfc704834d093216746b3842f023217243298a8b0c090466573899b132a04bc32283c506ea065408c87e081e709b4079412f85f6275c4ef8b7101720f5c3da81238546034208cc9dd1b1e364453c8835056e00ec10e823713e903164ee826d05f610c40628df300b625e41b38a8110b635ec6d28d1513c2083447c8133151208bc68e83071c122e9c2df85d90f920a8c24c86ed03da054433488dd1c5604260ca87e10e8e0e7432240f393ba19641b38a8101e60422089cdf3059d04264eb886f0f1a174c61a89de81e7009400686530c9218144b089de81831964330896113bd02de51183b280ef0bec136835f00a310c421f80c1018a288a01fc9dd004a00344eb80b700ee00fc0288b49110e26444ef8067800a03ca028c9dd12f22214488868b13c208bc44386ed13be16f44b0856106ba001460f80b913361ecc37d84e5033601442208151135e063c48f821905b62174475840509260464469403f80ce275c012868b095200fc5a486a507ce16141ec81bc807f2dcc24189dd182206842a2813d1a2a019c64583eb13ae148415c8b8903822b6c59d8157004a12a403b885b001a02dc4428e091af61a2c6d2820d1a3a17643e4803f00ee275c4f0802513ba1a2c443867507d2074422085830aae05441d88ab109c900fe01482b1110e19d412281e11ace38ac1f481d11ade01cc24885830aae153c6c189a3132a13946c78d91100e00fa07fc1130f6202e203bc9d7004a01da05bc109024627741b0806713ae106c012800d0562221c4f280ff13c217244ef856100fa04bc25784b30cce20040b280b6825f15842e4888713ba1a2c20d838f0df602dc1f3819b002226bc092c0d514e101f62e4807d07fe1e9207fc9dd06c208bc48a818702de058c37a83070afa0c5c511858f16c202145ed40fb93c208d40a7822f020e03ec07f82d303b60e9c170412393ae009403b412184da0d8417982ca80e7359c0148d6f02ba0f1450b82ef00e5043e3f082a68213019c4eb802509521a2c44386750242048c08489e113be043c1ca41238cea221c4bc81d1021e08ea090c9d700ee0092087c9dd0d16160c2ab83b109ca066c0c3410990de239c4be86a509121d941f387eb0f661bea033c9d7004a277403382b113ca031c1138a3f07860034443810f110a1bb409183650b6605d40b489df17b6258400280b9010a118433080f30f6a042445989e1037605445b0869d135e048419e4123804a01dc4eb41139326015c04b410f804a27740338887018e089c51f89d706c2043c1b2816913be2f6c226818d08c210a40a883090211043e4eb802500ed03e60df801a80ef277c5ed84610035019e01280770cea275c25483c31222106c011886f110e0fa403380250cea221c1f4886f13ba24444eb868b0836087c0ad86ed03a211040a883dd02d2177419c818c80cf278441086a512fa12243fe88c90692049403381230aa61ed44478859015101de4ee83c3004a275c011826d06ce29f44f2843100ee277c0ad89610ac20f3419f812f02ea0f8a03bc8710952244420d89e10b921a944be848909de1ff4410812509a61ed403b812281e3360c1768be903a9038631680e481bb0a1c1284025804a277a039c49900e5034e1d4818281931a64399407b8786268422840738f1606445d181a480cf27843d88b9707b101860bf849913cd017e6b38d1d0c8a01ca027c461061d00964eb8025001a279c02f8ba3004a1c244f389d7108624e4006888710c6278c4ee8961009a278410f8ab312ca0614107804f059227a432c8c350dda004c2818a8080bf221c3d58411096a12c453787a4809f275c4218467004e2bec537404d92c20f4a012c9e3004a0f0c4f4402593ce0094442807513ae019c1e6807b12c2278c4ee821f15660804256820f01ae01344ee89e300f61f7a026c88706de034c386870b120e2fcc0738b8111c61c5c3c7402580ce02fc03d89e313ba087c5598201019a27743ef821f13d2298c1b081870afa0094064804f009a017c1a8835300c103261b0816702be0d141fe89f080cf279c442800d13c225f44f389d7019214a46468d150ae22dcc2418c5f027e0fac4ee8c11034215140f28b3b02ae34a455f8b9b0b6a01ec6d289611be6181411c894d1746359c71587b906ee2e2415c852110de07045b880291ade0384256806706d623cc03a89e90b22077c70482b3076503264f189dd0fbe01ee4f1807b078627a203dc07500f5022e4f189a1110500ce019857b191a1e6c5e080f117f501ee006807b13ce221c4eb85291a52022c05f8521171238ac4f486091b4a25846f98c8d13c634545b9848313ba30444b588830406074c15c820f134215140e080d706de382409e8adb019212644bc86ed07d62cec32e8abf173603742948c8d13c6216c3cd80290be208cc6b780f91acd03764ed80dd09b21584488871712e2024c00740f988da081c52140c983a6070407889db17f61d445e280c881e3216c1dc407b93ae022c4f4860913c603e425689a11c12279c24c89d713d209b405f8521171238ac6d2800d12c237cc6468d1516e6120c4ee8c1112d60d9c0e9807b0572083c186854510a2216442b884d0382) (ReplayFast.packedGroup 6 0x359c5b9848318920b7468a8c8d07d602c42908b8903a61fd459d8157085e314c6d28c11057211c43cd8d1d0c8a08cc6b78621052a2ff420d85610d2604d41a3858d094e0f6405589e11c5638244f183c31be60c046bd80f6811f006424c8e091ace2dcc2418c4905ba345464683eb0162275c4f183c304da279416885211712074c3fa8b3b02ae10bc4ef83671b4a258400681af13b62fec2b08693051e02cc6088e2b061a037c6f98bc50f360a5468e86450c8e0a4a00cc26d13c600641e1865910b62dcc2418c49191a02c44eb89e505a214845c481d30fea2cec62983671c5601ec51885f71af637cc6b38b730906312416e8d1507d6055c21789d70a422e246d289df12c200340d78c11057211c43cd8d1d0c8a0f14316808f13c2317c2b8897d0912017c2a5894d0c8e1ed40728407146a077407a408f946e22bc41c40199ace2dcc2418c4905ba345464683eb0162275c4f183c304da279416885211712074c3fa8b3b02ae10bc1b389df150236944b0800d035e276c5fd85610d26304421f8e2b01be18246f98aaf026a35ec5e2841917820a544908d1d0c8a191c4f08c5f078a15c412b80e08013275c1b3800d0032002203bc9db122203fa039c9d70952277c17d812307ad012e1b0869d0bee012c518405f982227744eb8521070500264ee897d035e27a425486a5091221bc13688e716322ed40e487570ec61da42e3800916a61b5c0c08909150222144ab849680b327844be84a90d4a270c41088e715c6054421487e9047a111455340519af603c2012c51b023900364f489d7004a00344c640498296017c0ca856f0fc1003600689e6807f0f0c06384308077256c4868640803309b41af8077087e2794304895f06450036006802512f2127c4ef400d804a00344eb84a8801b00942d38049007634a468a8b73090600fc5fe811f0a8a04f44ed89dd10b63044172857b15b6192c294865d1af6009400689d700a225f400c8e09110a014c1ba8d67085e277c2b880050bda01644cd899506ee052c039891f047638ac24c89dd1af636941178ba7106a043a039c9d7071e25f4442837515e60b6c2b4843d120e1554576401980a2012401d8d291a2a2dcc241803f17fa047c2a2813d13b6277442d8c1105ca15ec56d864b0a5219746bd8da5004a00344eb80191c5637cc24c80531ace10bc4ef857100ea016441a83770cd21f843168a1702e204e4150812b0a62388c0b08dfd1346360c6b7802900e602e44b0888513ba0d8442d89ab085231240438c8b0cc202ac06a83d880e7317c6348b4f18921452022c799008a0d8a02ccba5189211c2028c049007634a468a8b73090600fc5fe811f0a8a04f44ed89dd10b63044172857b15b6192c294865d001a35ec01289e102062afc5cd8059007e276c4ee804913c208bc1b089151356061c02880fa80b3014c6b383770296277c4eb89dd000a38ac37684991c1208bc6bd8da5002a247c2998ba703da1f846f9819480a725e4442895f0f3210ca028c9dd06c20a2c1838a23011e15f2024c02513ae21bc02488e70692122403f842700a6275c012804911ce109c0288695079a277a028c9dd06c200ec012804911ce00342e484890d4a275c21384630a3a0d2428f886f00a21c34376824507ea0acc1d08891015e05044ad826880a725f420e897680a3122435284630a3a147c473842700fe0d244be88871502277c4b0838f183e0d7436e818313361afc2ac812d15c5012668a803b1a522dcc01f8bfd023e120c2a289db13ba216c60882e50af62b6c0818abf13ae14845c4829b00520784294813d0c9619745cd886f1af63694012800d009227844ee8361007614a46948d1516e6120c01f8bfd023e151409e89db10b63044172857b15b6192c32e8103157e2e6c6bd89d70a422e24630829b005207840a58da5004a00347158df30c5a039447d89df0886322c0ad821f12420db40b38c490686112c304817d02010126704888512f21bb41228e2b13be16f400280ed0bda1adc6b38073132a35bc6c189a3002a246c0f4403b804a003432c8049004a275c01d868513bd01264f2895f0f3225e4219403b93ba0094006804900761a9402983e68077003402889790932382401f89db13ba09b41b38a811a2a2dcc2418bfd023e151409e885b18220b942bd8adb0c9635ec6d289d713c2040c544815700b20bec02d82d70dda23e411785bf0076322c165815103da083414388dd1a3a17641518df30f9219a4715810880b334545b98483007e2ff408f8545027a276c4ee885b18220b942bd8adb0c96040c0ab8c6100a21264704800d1af6369401289d71712148414d8d1d0bb21f240298c8b08861884715811280a725e4136865906ce2a0401189df0456302461a87b506822e82028c077007e276c4ee826d1be601241b38d1516e6120c5fe811f0a8a04f442d8c1105ca15ec56d864b1af63694012800d13ae2e24290805313ba09b432c83671502008c17e887100a227842e4897d10a6122435284ef0ffa20844cd89950a3e27ac2ff8bd50a3a134c49588fd0219014e64583e716762f0411286a502ae34742ec80530a6a278463087c903da08c4221818706fe19a431082a5033201643168e2b067e0bcc072834d060e0a144f78c49055d01464ee836702b624840b380b4809300fc4ed800d13ba09b432c83671a2a)))) (q (q (ReplayFast.packedGroup 6 0x277c00b89e7006a2782015c9d7002e277c4f0802b01f2279a015c9e713c2275c4ef8017001a221c2b0802b0ac227744f4888713c206bc0f7836500b20e3c37d80db0336019c4ee8361089a26bc2148124805701f4015866700ca2642015c01713ae277c443838f0df60be200bc00d13c6005c0d689dd005627840da81b714761bb44c1856713d21a743aa89e706ea081446e402b93ce0024443800d002e0e2c4f189df035a275c4f489e1036a06dc51d81af009200ac386843f0e160f344ee81830ad20b9a024c961110e27844be89e308ce185c01f87a70bc2083c112855906e212b406980c710de146457e402b93d200ac34e8c32807f119c4c4401988ce1a3c0bc401793c6005c1e189e8802f005c4ef800d035e1964076401793d2277c03a89e3002e00240068051035206ac34e8e2b1ace32345b9848300322fec08f8545007e31243fa8b3b06ee314c60882e50a5234a468a813d07d6197421789df13ae06bc4f38c4912f238244ed86930836278c0638c8d1a2a25844428499002624442b0894d1b4a1c043da831d07ee35ec39e86d7178a021c6f9804880a338ac6b380090a5234a46468d1516e6120c00c8bfb023e151409e83eb0cba10bc01f89db18921fd459d8377078a314c60882e51c12277c00681af13ae278462f8b710ae200a46b7815d00c201b40388867183610d428a8df50a960afc47d8051032501860048d67191a2dcc241801917f6047c2a2803f13b631243fa8b3b06ee277c6298b71005235bc0ae89e118be38ac2948d291a2a04f41f5865d085e0f1460882e513ae00340d789e70ae2312470486930836359c64689e312c2004c48885390aea36942308061061623ec2a5851515061f2c36083cb120d00fe4f4801713c600344ee803f13ce00244ef801913c2275c4ed8693001a06bc4b0857513b6158448888850dda30d430f8093117a005201fc1a90356245434e80b68033359c00485291a52323468a8b730906278c006801918920b741f5865d085e02c40d581a9146e005c06389e513be06bc4ee8c11042e068421d87f516760ddc1e289e9009638244f389e90d3a117c715820912c212640098da5007e0bfc17b8d7b13ea25543f08df30329006600c89e680ef21bc376800f01d214245e640738e1215e200cc01713be359c00485291a52323468a8c5f16e6120c4f08571027e0fac32e842f001a06bc4eb89dd18220684624854510d2314c59d8b7106ee00a46b38d6f13ba306c4b089e3044e031c45685751c56279443780731b4a126400c89dd044e27a4159803f08a2041c28740199c1237cc119401793d2277c4eb85211712359c646800916e601dc624801713ce002400689df00ee359c2948d29191a34545b9848313c6312416e83eb0cba10bc1e780b115b62cec1bb8e2b035206ac34e8a371be6023c6308019001a277c4b081af002500666d289dd0032278c05a807b03fa059c0c340199c1212640f38232802f276c5fd828f0166005c0148d6f13ce00246b389df16e6120c62480b117f6047c3fa89db13ae14845c480a7051e02cc1ed837702ba14a46948d1505ba0fac32e842f078a1a4c20d800d035e258429c8911182213f42338e2b02220c7400c8da5142e0bbc4888d671be630d40b98a8303660c2a047cdf313be25844eb800d001201dc6b385291a52323468a8b730906312416e83eb0cba10bc1e780b115b62cec1bb8e2b078a21bc2908b89035e2774608807310b6196415c8da5006618b40148d6f02ba285c0b9830b11f6009c34984fd0ac224442f788a9026901de4f38d7b1c5627844ef800d035e01cc6d280091ace32345b984831712275c29089e113ba074c2a2886916760ddc4ef8c11057207045b880291ade05742948d291a2a317c2b8813f07d6197421783c5142e0bbc6c18df302e631240cf407392c225f432c832e804f276c4ee885b1822275c2908b8917fa32345b98c4905290066384866c801300244ef83ef0012277c00c8b6d13ae1a142368851001a06bc4f384a9013625b408a401993d2278c00c800913ce00340d681af0b39006600c89e10012277c00681af0cb208e200cc00913c60ef44ee8367001a06dc0da827113ae21440bb868d067e22c4216400993d200241dd826d001227741b3843f001a0e2a009c885143100264f3800913be258400681af110a25e4197400993ba277c4b0800d035e00245d188850c0900264ef801913ae1a1401d836712c209b400681af09522a0421f80270c121814461899b00260d9c4eb89df003209b4006843f1be6279419f8e2b1892369418b812100120d9c136843f062e04844b081af0c12181401c833f095207d40f786610cb60bf41f1887100e6053c0d5883913da05ac50a407393c209f451c81f28013322c00489e118c201dc118885b08be0d346bd8d671a2a2dcc24182dd0162275c2908b8903a61fd43258b3b02ae10bc6298c6913ca0034608819d00be174468e8645078a18b43f08a170522360c6b786210a960a5463a8a350386061a009c0ff02b202e44bc8c350f6a105c04782fb11a2004c15180730e8203444f0870b07960baa047c9d7082e277c0028609095212841f684d302f60894350884d080a08a40fb8447094621da00cc019110a00340d789df12c225e44a689d713c60f0c13689e505a20d9c5408df31c56023c42d84991c12) (q (ReplayFast.packedGroup 6 0x1bb40e780af014e2b2c579805d015617ac35185f50ad2172c39888a1003101a64f489db0006098c4258002807b27a401e8263000500f64ef803d13d20c840258069063e0e5c4f3811680ff068c56680bd0661013e4eb869310c61bb420a859b014a164c2c187730142013c566406993ae012c25580b5000601fc48f891d12362a0405b82df0512275c4ef80690d2627a43b0803d062a18244f3822311de16b4082896712d2021437840b793d200f44ee8321063e10da04ac0d70625023e4eb869310c61bb420a85d30a36164c26380750b4a211c41d873109e2063203fc9dd043e275c02584ab13be27a403487610d2600f418a8609035a218c37689e7011e025400286b708b201fc211876b159a2d5c61081290f0a1e0c2a4409593ba00f44f48321063e10da047c9df13ae1a4c047407f8c12218c37689df13ae118403f85bb01b20762034c9e90006098c4ed8068811f218c376809910362c5203fc9e913ae025427b847b01f901a64f48003069e1ccc01e83150c1206b402589790f560df412989dd043e13dc0f1403d93d2000c131803d13ae012c25589df016e1d845f980e7067a277c4eb869310c61bb44f38961110a0204034812716221c0404c881900fd00f605b81ad12f2012c43186ed13ce277c4f4800313ae0d3c0478a110e1a27743b58343043e0d8400288dd007a07fa05bc9e90006276c131808f9096000a012c0930049012e05a800313d209bc06680cb098225e44f389df0096275c13184ad13ba0ecc0738aa70107279c44289d70d26035c043404b93d202d4001826f019a032c26089db04c6212a015c0b70096277c041802b13cd020e04789d7009620fc25589df01061d62047c04b13d2276c001834f0f2a098c135833e8097012c46a89de8097000c4ed804b07922772025c9db018225e44ef89e900060d3c131804b118e278407681af0f32258c21989d708da1bb4437873308ea277448b8883183a080c10782db011e2b12060c9e9000602d413184cb049d01863168060816f0f0c4f4402b81021e644b18c310056004a05ac9d713be193c4f34065959e05c403240a78006275c19280af1619018633f8061142e029c1e3406793d2000c35789df0b6a25ec4eb869312c21b542b0803f03f61b0437186c7039d01960328067043502ce5b989d7101a0f442a540a7814e04aa057c9e900060d3c399400d93d20c8418f89e3077a000c0068c048157275c35689811619029e567806480d301a453740a38e62131a04fc0070b31026e3cc87f70fe5025e0358c28812b12dc23087ad053d023e45f876d013e028a03ac9db014a024c20a8bd080af34a4594807480a3120c007854500a2241402b401993ae068c26980188117275c25584fb139d021e00184d904c20af2041c41b13ad01fe4f3856113ae1a4c2d687230d821054263407d8e022824052850480f734a40e240758a52186202ccd7b00b101ce24181a113b9001e4ee8381000d019e711813680cb388c54740639a3e1762030ce2b027101662fc814a80af029c56d40518af62b6a025c609067900fe01f89de80930efc161404581d6277a020c06300ad00d60078c110a76070401a89dc80770b140d84039871206c201ac471120a02ca018c01113b900be3d8888d086500ae49e85c30b8229bc36985ca8053277c00189e313ce25842b089e906c20bd4442821f13ae1a4c1318a3101162a0436381af155e282420a87c30b56061a00fc5b5180d006e12480dc802f1ed43d58972801f074c4ee400d81860102004c7b5153d000e4ef807513d2279c006800f070a0e2c001871f13ba039c00486ed002e277c00a813b0f2e0952007c979002e277c4f4800f093e279a007c9e713ae005c4ef89dd0036001400489790bda266c01d888512c21bb4342800d035e038c00f870d001d007e00b89dd13ae277c00d8005110a002437689d713be005c34284a906de003c00a80c90061006e01a800d008a00e400b80531ace00242948d291a2a2dcc24189dd182206842a2813d13ae277c44280b90f66006c62487f50c9619742178c531be60d8442d87b51c5625e42f6898d1b4a000c1868327016a0624015802f19162ff459d82e506ee021c1e280290c5a35bc0ae8a1702e60c2c47d8295171208ac018801e806b005c01a89de808b005c4ee89df08a200d6115886f056500c64ef89e712c2005c4eb84a9079a241c2ac82e9025a1c5c0bd402f93ba0d840a7816f155e061c4d78b76805727744f481ef0356196c0258ae28007275c4ef80030c9e279a001c9e90005007e039838c8007277c0158017001201a44f3807507f200ac00b808313ae277c34289e1001a27741c289e700ea03e44b0837b051206bc1b081c70f2e114c24e83a3062209cc1a680ef007e2b6461a8a9105660604001885909360fec156858f006200bc00f8146805727a400b802b13c2277c4be849f13cd00ae01589d7002e278425984af13be279c44385771322199c055402b9a2a00246948b730906277460881a10a8a21a44ef802b17fa0b944ed885b0af611dc55f803519162dc40148d1d0396005c4f0897d008a359c6b785290ae2317c09f864b0cba2e6c4eb898d1b4a38ac1c789e71be6092c1198e0913c2005c00489df001a06bc4eb86a516b601fc13e8907012900d64ef89e1002e00d433589d713ce02ac04b84a6806b) (ReplayFast.packedGroup 6 0x7a004c9e9078602d44ef89e90006275c0068979001e097400485b513ba0d9c35783c9067e2a044ed89e70d262584295804d003e158401f804f05ae1ed4049872305be270406788710239002605a800f13c200244ef89e713d20b5c08b888512c225e45f680be8033016400c401793c227a40a78329004100264ef800d12f2279c442896113c2000c4f4800f04ba275c376886f00121eac2eb84ab133227741b3821f07921e0454089db160a187c2b088e9011e10e2004c86f13ce22144ef896113c2000c4f4800f04ba02d44eb82df13ba0d9c10f83c90fbe28c454089db00361b1c5828aaf0d26158426980090ed200743da8017138212b41408c2100ea0da200ec9df13b615844eb8693043e27a405a800305be003c376800d110a258412e89790172253421c81af00ea220c1f98877019a0a040a48307153d0026376800313d209744bc89d711ba054443b879f00ea0a0400482b48037003c05a89e90006006c18c801c803318b4593802d00c9003e00689790056359c05a8b730906312405889df13d2000c4eb89e71be61264442800f0ae2007c02680171b4a12b40118263018e32344ee8c1110de2e2415c807306d614840288067006a00e459d89db004e2984493806300ae0092007c9e7001a277c4b0800f00260204537811713c2000c4f4888512f22fb44ee896b041e220c4eb84ab043e1c4c00085d710c600643768263103e1a5c3a6803701d21d3c36087e5039d0096704803c801f00947048c6113c200344f3888513be258424c8df31a5225e40158d6716e6120c62482dd016227a400189d71b4a098c0148b890a42003c3fa87bd1822017c14e803b0066247c0578a8113b62fec5828aaf008500ce5b9848318920b7405889e713c200a45c489d70a42003c3fa8c610f7a00344ef80251be6369402f829d00763044704888509321bb469489790056359c4f488db154e0b6c085804913ce00340128979154e2dcc2418c4905ba02c44f080291712275c290800f0fea31843de89df1be636944ee805f053a00ec60882b913d2382424c8d290056359c42d804b035e16f41018033008e2e1401e8083004d012e42d8b730906312416e80b11712275c290800f0fea00ec60882b9016a000c16f89e904c6279c44289df12c212646f98d2912f200ac6b3894d0c0a1ed400b80cf004600cc0238b85007a020c013404993b62fec021c11b008e2e1401e80b3191a17b432d8ae2807b34a403d8b2902ba01640304029801a22144ef896112f202d44f48003018e005c515894c804b00644f089e9062e0c6400ec00d13ce277c05a89e900061b7c34b89db002e02e401489dc803300644f3888513be25844f4800304c60b044ed8561067a039c5f986c705562c144bc8aa7110a1bb44ef89db0ac2275c3498961000621bc38d809d00fa2bac233847f0b820f641ef84ea803327a4001840913b900364ef89e90006275c4f3800d04ba00643048315063e0c840248983004a281c025805513b61a4c3b089dd06ce089c02d89110b0e282c3748745003a054c01e81550f82084c19f834b00ba010c108405d8bc607f40d781b7070e20f40ec82590d82021413c810480ab27a4001800d04ba27741b382f0809727a400c831f06420094503804913060c54304800d13ce277c4eb81ad0442161c50589dd0fb622b441e804b13d22774006836700060974178404b93b61d84488801d007a156a012c9e700321824024805513b6275c025886513be1a4c05a800313d21d8425589dd001a2444012825d06ce0cfc02784d700560b7c144884304ee2f8c45c4055800600344f489dd06ce0caa027c9df13d2000c4eb87d7181a1b1a024c003001a02d402489e913ba000c4f3805513b624444f0805d13ae012c2558865016a277c3b0801906420c7c18a860905be0a2421b8005009e0414042825e80bb01544eb804b0956277c4f489db0ec21a4c4f08019062a182400689e700da01bc20a851b0806211c41d89dd043e244401e80930b2621dc3c985a50b520544046890a80ab0034001828313b9013e4eb8acb11de308201ec9db082a1eea00cc00313d2003412e878113b9003602589e713be27a44eb86ed007a27844c189d500321a4c3b0805d0c120c5418f832106ea27740348a07044e013c4f4805d00d200f44f089e7062a27744c1860906ea012c4eb89df001a20f40028354809f013c02a883d1692001403f405593ba27a4190831f062a18244c189d7180a1f6c02a81af007e07c4360891f066d013e4ee898306ea277c4eb869313aa218c035808b123a246c04a8c05096e2d242d78005159a02f419a804f0b9613e448788a5171902564eb841513d2000c13380550e660d5c2d587c28117218c3768af316f20262034c04b007a278400c89df000627a402e89e7062a260c304837513ae1a4c43186ed09560dac131809480bb000c17a805d13be275c00c804b007a27844ea86ed13ce247c0348003119e2772034caf30ad22524045405d93be275c00c8693009600f44f089d510c61bb44f38003095627741b588cf05ea247c02e8af30d960aec0f885f5007d00664ef803d13c2260c02589e713d2275c4ed80690c120c541ba89dd0032003441e800506a900664f3804b007a27844ed806913d20c54304800304c6275c43184ab06d627744c1837513d2000c1a789df13aa))) (q (q (ReplayFast.packedGroup 5 0x9744eb8367053212a44ed8761003618245408243010d00360088bd4800300044eb80190006279441f8795042a1ce42344001801e27a41dd800f0006000414189dc800300244ed89dd13ae12dc00c800d001e000c4f4825d170e000437e8004801b1eb40f540018032275c25b800d001e000c00988131036002c05e80008027275c00c84b70d0a1d32000cbb10002004a00cc019001e000c14189dc8033003c4f483bb13b6006453e89e48033000c00789e904ba27745c3801900360c7c0094019803a003c4f489e7062a182400182df0512275c4ed876113ba001400f808500322444082401f84be276a00ec9dd003727a4001825d0111006643289d70d6e12dc47788ed0d82135426984150d52028a008c01100150036006800f00060a0c4ee400d974600344f289dd02da000a006c00d1746003c00189e904de006c0068ba30006003c5a3887113ae27a413784ad16c60064005803117a900664eb800f000627a40068b6317462d1c438826f095a276c3b0869304ba007432986fd12fe277430489e7000a24441f28019090a1b0437d86d10b9900764eb83e313cd006e4f1817713b900664eb806d00de166c32984d4801b00244f189db13ae279c00c865f0b06151c006401993ce0f8c4eb40138512096a007c00f0012278a007c979000627a44eb89e7017217b44b0802f0f6627741b383331401002e4eb8071012d001e00389e300162772003c00713b90036020848e800f27a41e1800b01760244348800713ca16744f3400793d202440058007001a0f0c05d8ac304161a440d5869d0f9a29343e2828d10e2069c4bc83f1090a0cb44a6896113cd0036003801313cd001e00d80bb13d20f0c4f084890dda21bc18d830500360b8c4f483c3017627840068489001e21bc376831b059a1c34694800b191a2e24608809f03ca2cec1c08007047e3694048897b0b6a15c42068c5f1a2a055c2948abf0caa026c6b38c4906ee1ef4530886b13ce37cc4b0849900323824159842b0c2e089440581fc801f02ec4f483c3012216dc3ef89e70c12003a00dc9e109121eac4bd81e2801b27a4048800b015a00341e1869112f2006c00e81f900f21a743e687c514ca069c449889503a1007600d809112f227844f388850a55006e4f4800d0786002c04880ad0d2225e4376801b03f201e434e87cd0f8a18cc146831b034e121419689a71299006e4f4800d0786002c17184d1015a1a4432689db044e27843768979081a21bc0de84890f6a24ac3f680a9008a0c7403b400d801a279c009c09112c21eac4f48013143a30c2006c09113c200344f3401392c2004a007c97d003d00364be87ab110a) (ReplayFast.packedGroup 3 0x98c19289dc800325e44f48001093e279a000c00d0006279416f800f13d2098c0008a25051a02e44f340018022276c4f3800313d20d3c4eb800f00020914437897904c61bb42f6899513ba0014057800b0d6e073c3b688ef09f21012008c9d7000221bc00189dd000a0e92007c9e713ae003c327400b90de002a007c9dd13d2000c13183bb0dfa27a400183bb13ae000413180050dda003c0578014801f275c00289e900060eec131828905be29044ed800100060e92006c00d0012278a006c11713cd0006000800913c500064ee89e9001e00041dd800313ae05b44f284a916c62d1c438800d001e000c4ee89e90776)) (q (ReplayFast.packedGroup 2 0x344f480030172127c40240098012278a002c9d7000212b400689e900060eec1374001800200244f14001801e000402989e6800325e44f48001093e279a000c001000a275c00783cd0002279434289e90006003413189e701721ed43d883050df6008c1f38bbb044a27741b08017087d00164ed800313d2) (ReplayFast.packedGroup 0 0x9df000e275c000864f13cd00064f38009000a25e44eb8001095a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800080a000000040008000000000000010084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800080a000000040008000000000000010084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800080a000000040008000000000000010084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 100, 159, 174, 205, 207, 215, 231, 234, 243] 0x804800080a000000040008000000000000010084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
