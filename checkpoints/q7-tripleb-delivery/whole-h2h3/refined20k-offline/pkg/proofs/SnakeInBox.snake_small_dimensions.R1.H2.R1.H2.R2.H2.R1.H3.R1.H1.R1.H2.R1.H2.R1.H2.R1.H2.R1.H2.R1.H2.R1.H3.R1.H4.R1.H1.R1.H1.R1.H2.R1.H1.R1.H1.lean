import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa15429815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d84b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x11018f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x14227c48821) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1a625c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1622a453889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da39462865)) (.fork (leaf 0xf21d432835) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762d459893)) (.fork (leaf 0xf616c2981b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d875) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10f1c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x10218428821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4d897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc2d7e23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa15422815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124818))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434831) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822c4578ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x13a2544681d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda19431825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x13625449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbcd722e2)) (leaf 0x10d1a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c457891)) (.fork (leaf 0xbe16c2984b) (leaf 0x123816))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xce19431843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1c62cc51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742a815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4781f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c456891)) (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x11518f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xee19c31847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043e841) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d432855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d459833)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1a228448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x16629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0xb614c2581b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc678af)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xf61742d853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1161bf)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11e80c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1181ef)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea19431845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1111a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xbe16c2981b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744d895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f4768bd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x15a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1642a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742681d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b454831)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11218f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x2022043f841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1622a452889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb255d2b8)) (leaf 0x16629451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f89b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc357f23c)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc4782f)) (.fork (leaf 0x1aa1d42a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x10d197) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1622b448831)) (.fork (leaf 0xf616c2984b) (leaf 0x124898))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f470881)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x122894))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc728e3)) (leaf 0x14227448821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc157b2f4)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1121ef)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x17a2744a81d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbd5732e4)) (leaf 0x1101a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1622bc48831)) (.fork (leaf 0xf617c2d853) (leaf 0x123896))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x388590aa14c29051822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10e1ed)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b806)) (leaf 0x15a29451825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1742d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822844e891) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d432835) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3d877) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x17a2744a88d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbc5712e0)) (leaf 0x34c3985b0a814e28843026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb355f2bc)) (leaf 0x1c629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x102a03) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744681d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1c5)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1171bf)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb155b2b4)) (leaf 0x1c22844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xba16c2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11e88c)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433847) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be35c678c7)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xea19431825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4f01e)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x15229c52889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a26c4a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x16a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x10e195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150478d42d99eca18747b3415d9eea05747bb42d796e2119a167c2cf15bd0b3656f86b505990b4642e885b02810b3e3c38b910f110b3656f889f0e321e1a10cc21915c50af65548aab15f90aee2868b5d0a1d0ade5788245056d0ae65778985174e25fa094c12915d90ade30485f4856b227c43842a595d60a5c5af83b0852f0ed457540b381662b9214ac5f115e10a4e1a8834b027d0a3e2848511010614f40a1428b95c606642d6819c84bb0d7412e4289833214aa13dcae5031a0a8a109c21315c509de26382758c5617b2136c9d513ba2bf2135c62d15c909964c6826484d30fa41f5813e825304a44b5826593220522131c76d15b909761aa813e84b72b9431580b1053109565aa885e846f2a9c54c85f4846b2b941518b43053d08ce0588ae484632474575412995da259c094896a845f0f841ee813e83530d5c0d4422d87ce0f9409f422b87760f040a142299f2e3e9a0d1c1a31ba1083e0d18dce8413068c6e642018346372a0ffc1a31b91058e0b18ce683fb058c67241fb82c6338a0fac16319c107c60b18cde82cf059c66c41ef82ce335a0f6c16719a907ae0b38cd283d3059c668416b82d632ea0ecc16b1971075e0b58cb683ab05ac65a41d182d632ca0e7c1a118a507360d08c508397068462741c9834231320e3c16d186105de0bb8c20838b05dc60f41898312304a0d2c189182105a660181a502d22fd20d7c1a517e106b656d87d6835724dc57741a988e611820d3c12f15bd068e6e280011b8d06761078ae283372804501814080732ba41bc8039070105ce6148c2b01531be40548aec82df1c1c577416b995e054c6584167999a333c0b2c19b15c9058e66d815719b904263938ae681fb320c0848c848017002c64a8c83190a0584005819f0342325407e8c4318a631940058c9718f631b20b0cc571662316207ecc85190630e45938c3a8017069c07e81a118aa067c623819d186e05dc613816502c6059c0b5816f02c2002c7d28fa3176d002e0058bc482c305845e9416f82de2f720b5c16b17d5059e0b38bfa82c7058c605416582e6306207ec1a1033e05b40bb818918d231ac62b8c5918a6310c6228c39187630cc6108c13034605a40b28bf317ea2fbc5f180fd17c1068e6018bfd17fe04640d141a798fe31b20d2c1a517be053c5f041a582ca2f8a0d1c77b15bd068662481551895067e0b6819d186905b60cf81a102da05a40b28c05180e2ffc5f98bf517de2f8c07d8be08343062460a419f82ee308a0cec19d031205cc60b419d82ee30920c4cc0d0006303a0bbcc1b02a230720b9c16302da30220b1c16702c62fe20b3c16b02ce2fa20b5c16f02d62f6a0b7c16f02e63e8c7d08bb482e7002c5e1416f82c22f420b6c16302d22fda0b1c16702c62f9a0b3c16b02ce2f620b5c16b02da3e847cf8bb282db002c5e0416b82c22f3a0b4c16302ca2f920b1c16702c62f5a0b3c16702d23e7c7ce8bb082d3002c5df416782c22f320b2c16317aa05940b38f9b1f322eb20b3c00b177505960b08bc882c7058c0b28f9d1f362eba0b2c00b1779058e5e5816195b22f1a005cad5177100260048b830015057e0048b81001505760048b7f0015056e0048b7d001505660048b730015001e0048b57001500160028b0d000d055e0028b0b000d05560028b09000d000e0028b07000d00060008b050005054e0008b03000505460008b010005053e0008aff0005052656d8ad715f1050e56c8ad515ed050656b8adb15e904fe56a8ad915e504f6561800a82772af4005413994ca002a09bc8ed000d04a64758006824f23a4003412191ca001a08ec8b70005045e3f08006822b1ed400141118e1e001a087c6df0005043636b800682171b5400341058d9a001a081c68d00050406345800281ff1a2400140fd8d0e000a07dc685000503e60038683000903de0038681000903d6003867f000903ce003867d000903c6003867b000903be0038679000903b60018677000103ae0018675000103a600186730001039e001867100010396001866f0001038e001866d00010386004866b0015036e32f800881b3196400440d78c7a002206ac63b0011034e31c800881a318d400440cf8b960022065c5c5001103262e18008818f12bc00440c5895a0022061c4ab001103062538008817f128c00440bd868e001205dc345000902e61a18004816f0d0400240b5867e0012053c33d0009029619d800481470ce4002409f866e001204ec335000902661818000812f0c04000409585fa0002048c2f700110236178800881170bbc0044089835e0012043c1ad000902160d58004810706a4002407f834a001203ec1a1000901ee0cf800480f30674002407782da000203ac163000101ce065800480e3031c002406f818a0012036c0c3000901ae060800480d302f4002406781760012032c0b90009013e04680008097022c000404981120002022c0870001010e0418000807f01fc002403d80f6001201cc079000900de03b8004806301d4002402f80e60012016c071000900ae0368004805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17d45b885f0825f04bc099452190e22b9a066c1550199141640f8ae28a0717d457845018bda2bc227fc5f715e113f64108ae2881f103c57644fb8002230a27cc91715d513de0af865489eb1d9c56e44f38ed22b72278c87315cd13be4378ae689db055438944eb92fe2bba274c98715dd139e4b48aec89cb000418544e392d62bb2270c15913e9137e48c8aea89bb246c57544db82a605c2208c41115d9104e2098aec882f105c57644b382b212ca20ac41515d9023e0a8808e86f30de45744377829e00ca10ac21515c50d261bb8ae8800b00141a444d982ae06c2108c21115c507960f28ae089af077c5704081800602020edc1db15c1078e0f18ae085f7054c3dd429d853a2b9214fc29f15c90a6e14d8ae4800f001c17d42a185422b921d7c3af15d5134e1c08ae886ff0dfc574437b86f62ba2258c15f157d0ede1db8aea875b0eb457544af93062bba256c97d15dd12ae5418af08953002456344a794fa2bc2252c87515cd128e5428af089432a04578449f94fe2bc2096c12d15bd04ae0958ade893717bc57844998f1a2b7a248c1510dc9122e3c88ade89131e1c56f44858f1e2b7a241c78915bd120643b8ae688ff1e2c56f445190e22b9a0ebc86d15cd072e00486608313150c2a38afa82c3075c56e8161194631b464c8c9b194a1e746428c8918e6062462b810918b1058622881cb190a320c6368c7302c2062223dce8b06463a3223bc86f15cd07760ee8ae088e3037c06e813e88d7130409f413182622b7a232c9a313522bf2203c4071801072e0e58c8c85b30b647b5445385b23da2228c1cb191d05ce0b98c2c87db0fb461e444f95d2010401f837a86a30aac1548ae902860c641a88380881b0d5c1ad834d081a28a2226cf450b7a3d1a225c283167a0a1a224c5b70b4a2bea221ce39078638ea220ce8b13263a3221fcae906f2029c1bd443d907608fc0a48005028510ee6d5816d1b5110e66bf8d5b1ac50df61be8ae8886f227c436442d8e6221b2215c2690bf1109e57282a1053214cc03483448843017c35c8ade842f085c571441f832e2b9220dc46516c6117a1cdcaeb069a12541cd441994a60184514440d94a62baa205c31d0c3614221d9c98f13162bf2175c937127609d613a8af0839b0c6429e850c838f0c74303850883432a0449b8aec833f2b9415382a082db2b9c0b682eb11462b8a0b6c8a715bd05ae210899315d9059e1d98aea82c712f42c4850881fb053c348400b881610340b1816702ee332c0b581cd038e002c0b6819f034232ac64c8cad18ae31b407e8c59193630ac39b8adc81fb30c462280fd18b2315c64d8c99187230ec083877115bd03f66298c4118a2319c63d80fd1921071e0e38c6118da31da0e6cc6d039a31ec649800b195910366748cf28817341467b41d999d233c20bbc1d90816072c6498177039a31f2205cca9039632346418c85194e326c59a8c98839705dc63b8c6c831305a462e417782d2071c63141698396102c20681770312101c0b4440d82e630ba205c3ed187d101e205840715be2ff435c8bfe88172bac205840715be2ffc35b8bfc88172b8c5ff806317f9101e5fe805f17fd100e6db80071b7110066f880051be50ffe5748dff06b638021fec3fd15be3b1424c8ec687fb3b141788ec687ef3cec19b8f3c85b30b647b3860b1ec90b6616c8af087eb3e1c0af8f88839f3e3c0048f90839b071c63381cf07da067c62141c7839a0fd40b981c687eb0fb4620417382e62b721f9caef07e637941978de287e72bac6f188dd1bc90a6614c8ae487df12d414743ed987202cc61d43e59932326c3d587a502910f660a4815502850f2e25f83150a250f1e49283c6879328bc5d08a2a878f24a40a443c592861bb437243b587b22ba2086cae3103e045c0868148822f2b8c19a8117103d0ec61ed83d102850eae57485a100710e9e5728191067506b65718335103e059408b81ac874b08fc0ed43a395e229f45d28a8285470a8c572439f80ca01a4140439d80e601bc140439b95d608ac0a1805305490e664fc89fb02810e5e56f878b02220e3e3cb814886a32ba415382a9055a050c1e6835115f50e2e1208243027d020e57483810072144428480bb0106050a1c3c2d515c10dd604f814286e72bec16f82a7053d0dbe591828486db2b840db836795c205fc10e81e286bb0aa40bf828686ab184c156828286a32ba42c283cf07010d2e121808e80c323c447b814080bf018402f8ae2868f162c25f8508868b14f429f814281af001406b80d506910d0e576896b173a25b2088cadf0f1604443c3434184560dea19fc225100e2b8a19ec96715d90cee15482a080fb0a6414f807d06730aac0a1429784560a5a19bc59d15d10cd640e8ae2866714fc0c0850c866314fc0c0850e80c3018435d8aea865b1eb43d78afc80f701ec0a142d99eca3d9c16c8a9b15d90c8e4cf899b02910c8644f887086132cfc10a430793022bba182c3b115d50c0e6918d38860335bc1578d7085ff27844e0413382662b7a17ec96f15d90ade25e82b685f33d3c0ad8f50826b04d456f412f95be2c94097416f88c62dbc22f40b3816605bc56f42f79cba39c217aced302b23b52179cf7105e505760ae8f7a85e705747bc42f193d62bba177c4b705c10bb64a982d085d31cf43a4878c806b00d457442e195e218ac15b42db9e32)) (q (ReplayFast.packedGroup 6 0x1a2624a8ade8d0f032457d46798cf22baa342cefd1e223c92341c16b02851a067a285bf1e8d19fe2fe858702ba164c0ec82f303f919f629c8afa8cf735346b146798cf22e7c57586ab14a608c233ccaeb0d56294c26e46778a72169c29944e995de09940a488d709d119d637584908ce7122c5c7847e8ce32b7c3ca8703093119be38284908cdb0c4c09f466b925e24ac57e4669949228d45184667853a2cfc14f466581fa0502331c0fd03351986570843f0c4e135a1c3c38709e1197e0dc813e824313e426e81210219197625d84b9027d195e09f838b0cad134650284d115e1196e0b680b3091119660bc819509b5195e0bc81b309b519565298a288ca70dec5ad837e87570eac5704651836e2b82327c0a915b912fe0b684f086132b84110804103bd084e5718309042511ae25f846a8c8f0b741728afa8c8306142cd831d081618fe5ba85068c7b0c4427241818302078a31dcaed0c1a026c2074639849e093409f462195d200ec310463782da075a31ac4cf099a04fa319cae10b360614316c1db168a0772313c21d0442050a310cae9063a166c1bc461d8c0e17e230acaf1152a27dc24f460f8e5212421b4c36906d604fa305c9fd13fe0502301c9fd0c03236427d431f863e2ba21f6cf1d07d9160e77a8f0e84033b9c75d82008af73a44752457987e63a022bace651d0115c67328e7a8ad338fc72a4561838a38a22adce131c51100e7098e2e87ff100c1ff45599aea36222abcd751b1d15566a48d5e8aa735246b241f183e234e22a8ccfb1a2900ce0198d0e893b33ec68743fd87fa12742c18ee887fb0ff477b449d887a08042bd8ebc887b10ec2bc8ea6887710042ba8e9288030fcc2b88e7c87e70fcc2b48e6687e707fc2b08e5683ff07ac21d8e4083d707142008e2a838b0fcc0e281eb03fe376a1f9c3f31c2907161fb81c50ab636821fbc3db0ab2362a1edc3730aae35da1b9c3730aaa35821b9c3730aa6352a1b9c1f10aa234ea149cb510c0a2b942ff837283e3074424e8d2483a300cc0f88d10806707a40e88cfc801f003c006814f00b20a4c01943d987b6249c49883d107b10fd641a823908790be6573889f0e5a21b20d2cab3148d05a60b48c89034a0fdc65041e982d207a41fa8c8a85b30be416c458d8b1a0b622cbc2f90b2d17f62c685968bf73c5c79545f79e2a3caa2facf171e5117ce78a8f288be33bbc78145ef9dde3c022f6ceb1041d17a67448e9e8bbf3a1c74f45db9d123a722ebce871d39173672e8e728b9738d472545c99c6e392a2e3ce371c9917160fd8e1e834736540d145c39b2e068a2e0cd6b1b0116d66b68d828b5f35046aa400b801634c22cec00b1a5d05a62ce816918bd167662d8c74839f3dfc0e741fd9efa073a0f7cf7f1f0507667be8f8282c3058468c41af82c2345a005c1610016346a0bbc1af19fd05862ce81d903fa07bc0b08177199116760d78d028b3306bc68041cf9f02073a0aecf7302b90b667b182d88b2f3d8416c44539ebe114a2c9cf5d08a50be679c82f88b1b3cdc17c44079e6a101a2c3cf33080d0fb679883ec8b0b3cbc1f643fd8b063b92107cec3041d0826760820885eb3afc17a83fd1d990bd617a8eda8b0715ec2c18eb907fa3b222c1c2f51dad15ee75185799d1e15d673c85719cc615a672985619c7a10ee713840187e638420fdcde103f507d66ef81f483db37740f643ff9bb207aa1f9c1ff07fe10046eb83f31bcd10062008df487ff0ffc70141a39b4e068a0eacda503a907266d181c88807367c0e241ff8ab607fc2018d9d087636b2201c4031b75156e6c385599ae6155e6ae85559a8e154e69b85519a42127668681f183a233e20f4cc9f034907461fb849d03e207a46608c9d03a112766748cea87ef321c1facc5b18e105ce5f7817284532fb40b941cf8452073c1fa8f8c839f073c7ca422984520fdc1fa8f8a87ef073c7c942f985f23d341fb8f4285f30be47ab4407880e3d2c1fb8f40880f0be47aa43ed87da3d241fb8f3e87db0be47a9420f841e0ff4768420f85ea3b7a104c20907fa3b3a104c2f51db9080610083fd1d95080617a8ed883f707ec10083f31bdd08062008dfc83f70ffc70541f583ea07ec1f98dec83f710046fd41f587fe38220f6c1ed03ea0fcc6f541f5880237e20f6c3ff1c0d07ae0f581ed07e637a20f6c4011bed07ae1ff8e048347068c0f5843b1b6907ae2018dc283ab083c0ea843b1b6507562018dc0839308240e4843b1b6107262018dbe838b08040e2843b1b5d07162018dbc835f06bc0fd8161198a07b20d7cce919dd06960d281f503d6075466141a599d233b20b9c1c907da05cc0e281a5035e101a1c0c9ff0f92215c17d43759d6e11f475a42f185e22b7c24e8aeb13ce2bba185c00115d20e0401c837506150686304861f0c36068203ec07d15c90d2e0a880b1069505c60a981bd032605c22a7caed0de6268c4b5415f82be2afa216cae7113e10b22a3c3c9145e16f4575417b82a612ec0bd81708a8b10b457343c582a20f121b7c1510e2a0f121aec2a902fe0dbc1ae43a595c201041d2433b95ca063419d415982b2268c4fa400980122b1a2a1caad05122b92174c2e915bd09de13b8af08a832b743b48b8d04c5078623c815f0b1a191432a40a7814e02ec28641b182ae14fc0c7821d030206c20efcae103be2cdc0f0413395e2) (q (ReplayFast.packedGroup 6 0x1e6423f4603929a180a307c8510dde183a32cc1b30cb10d861b087d48d3b252439542fd924e0ec44988738826f278c34e4127824e2bb409b82fd0da9027e04f80bb0a59194e3298ae88aa316642a847e791fa23ec0a047e581962bea3f1c4c9099604fa3f0c853093d1f7e272813e8fbb016c1d647db952a2bc23ebc27d030a2b823eac4c90d911f4675682088f9f018457547cd8d6a0cd23e5c05b06ed1f1e31a86c88f8b27dc54a84a28f871f2417d47bf877e134a262c6d908fd130e26184c5027d1a4e34980fc8213042456e45ed8bda17ba3dec3390ec10f567078e16876b0f541da8afa8d6f07440f88303044a3422212c42515de1104576406380c61adc571413593922bb2098cadf02622c6409a47bb80ca01a414147b99d2a1ede3998ea905e91ed6010801908a205b403e80af15c9199e010801915ca0ce40578666828f051c3ce8ade8f67199c572407380de01cc141406b80d601c414144259d16109474647b1993632640a38add0df22b7a3d2c06b0f490ed671c83b51c751ebe1cc88c909f50f5671d8e3907aa2ba23d6ce3916da38ea2bdc57b04011e9e4a58aee8f4b01c414047a193c21e7e4e489c083cb2b840f28b1503c51e462398aec8f1f2b9c0eb8b9309491e363d28adc8f1714fc0c8852e86b70d6c57447898172050a036c27f00da0a123c3c5870d0b1cbc342478593b62bba004c8a900110ce615483388f070f7c30685f8814b14ac05285328f03292c52883b28eff2bc4315824502651df64a2894902811dee30d831b07dd1dde1888382856b0ad4573477595d20df45ac837a8ee708ec11e8afa8ee310fc22781428edf1cbc77e476d96b2104a3b5c6f302911da637688c902811d9e115837c8ecb05e457046dd8dba000c0a1476390a62a64543434195d20d3c1a04163863e058c57440c381862bea041cae9063a020a33ac0b30ce91d8657282a1164a0a723afcae3042a2c5c10b475b91fa23ec1684759806e00ac10a47558146050a3a9c2e303391d3e188813e834f02842094067834e019c09547479c463914707855a8e571cac337474595e218c45778947094108e668e8d1f047208fc0a1438f8f2a0e3a3a1cae9063a16241bc474183ba01fc26b442195d20c5c269418b8d6a11fa0bac1750316136a031c06308422baa39fc58908151b8e78285f30bfa05747888f250b0e164c17986e2865f23741978aea8e7b09a4362c6090d891cee0b682a0856b1cc415a473982ae052233fcaed15321b5a2c6caed05fa139a240cae70e4a11da226c719090108a6114867e87fb08a42c6437586ea11340c381730d220ff478445ed86ea17b2100c44d06ea08021f6c22907d91616114858485eb0dd417a4599830e16621ffc69107fd07160c3869102e6071471741ed8d2207b21edc18702e60f6c6c741f58d2207d22e2c6910b8905de0c3817682c3061c0b043f382e61a440c383f31cf507ae0c3869102e607aa2b0c173030e1a442b04373830e05cc1b9440182e61a440c3840083ff05cc0c3869103fe3952019c173030e00ca1fbc18702e60fda39ac173030e0f6c6c441f1830e05cc0f841d1830e05cc0e841e9830e05cc0f44169830e05cc0b445af801616ba2bcc1870d2205cc2bc45fd845217f216cc22905b1165e1148596880f08a420345878452161a2f8c44d0be117be22685ee84130dd4104420f86ea3acc1074733889a3baa397c44d1dd91c9e38e872102811c8e31785a9092e0b9c32581ca8e3f1c74390819a8e2b065c26d45658aca0cdc516470191061c0217ccae705f2227c0a0872903ad1c4e0ee803703c510de21b8ae68e23050c1a283190a151c3e0cc82a08e1b0c046be470b946a28e457e470995be03cc35383968e0f0efc2598afa8e03227c43c46ff9c720f6471d46fd82da2b9412282348df70d4c1ac813e8df3326c3ce8c988deb27dc25143bf877a0efc57d46f193b62702375c22b06520eda054c31f081202a419e46b98d722bba374c199042d1b9e5738451094a1cb416846e19c4a2bac7238e49088638b4367ce0d1c2d16767218e45088638342ad41af82ba164c17986e28017061c2ce81af1a121a04370800a835f06bc0054681844a33d2226cee109a23b8a114c44d15d63d1c34086ce82e72b845748229008e05ca1bac37515d11b962438adc8dc73e140e746e182ee058236fc5ab0b011b7650d8a190291060610e81808b7f16fc2d68a308db7015c02d8adf13c22baa36cc7990f362bf236bcaed063e1bdc19e42fd971a0bf236ac137024e139a354cadf02921aa41cb46d395d62b8c52986b502411b462d685808d9f294c57146cd862a1b22365caeb14a61ad427c468d82821f4c34646c986561392243c6c9090e2ba2364c9d315d91b1e01d8376810f021c0a146c58c5617e234ecaab0d391b0e16d8f248d833c34790416998da05a235fce431c2e38b235ecf1914363c6a112cd1d044a347a0c3ccbf030e32f2346c19b0d191aee318862b094114be2978b5f0a651ae64c88703095d1ac668e883b1a3d1a8e0c2827e8d4318242fc469f830a143a34eca4f00111a6e2df8ae28d330d941af813e84632bac26e8b9f04611a5e68e88351a3d1a5602882108cff3c1416d85f31e223c9433f46919ba60c7c6ea467d8a7619f2347c2fb02811a360a087bf05f51a2e7418e98820b03cc07781050219) (ReplayFast.packedGroup 6 0x22640864333848e182427f8281011a035415581e795d216a41a287eb0071029e2b3855d0ada15bc2b586de81170b840c285670aba15b42b785bd10fa022c2b6855d15d20b840c285670ade15ac45a84ff014e079c243837900762b9412284cb0e79079e54a89f715d215742b685bd09ea22041bc847308f211bc19e83431422230c543826b12e625e42d685a90cfa14745728ae3054e09143b082cc814f16ac575408b8b5616b42d48aeb15c611dc123885b10ba0184572808b090e273c4e88039014e27dc54a8a33094628d441f82bc814f0ccc053850d02860ce428c851d02aa1d8439d88c515bd022e57484f511020de4239847908de16f4123885b10ba0184314850d0d0e146428e82cb033e022c0f348c593ca1b4a41fc89908a118a64fb8a951466284419e46238c12091c5728339050a0b2c1698623107e09a2311c5f908d218a431180c115f5230e42d885d00c228ca460c0c90ace15740c2850c90fb134c2438ae910fa0df2378c8f30de113fe0c286090a250b861708ae4809b01341bb449b95e213fc5a9849a85c3159c2b582e0917f2b7c24a845e917b2b8c44f86ad066922ee2308b2f08d122e626d84708f7f1fac3df472d8d561cb2007c13f08e200ec00748b7815e04b2412c03b104922d60c286090a111b2e4f286ca916711c422f46f193921c94378467195be1c644f286710d5122760a087270d66227433246878a1a1a1c068c50901a214320ffc89707c621b40f58569114607fa0d7c6890b2e06ba458c4d10da1196e1808d58810b2b840bf81e5010a0a121d3cae503222b9415483a70cb60a72457cae30d4e20ec41448ad8b7a16b451445578aae0722455c165066922a619b8a2a8ff712845d587fa914f2ba42cd83488a9b06142a64297945223cc14b8ae89147388c3d68e248d133db434d8f6e87c7393c1f18e4f15de24ec72843e395da0f8c72844399ad210e2164c1090e321a240b742c585920b140a1489d81fe03ec57487c70b360df244bcd33048e34d2386cae51ab6359c3864247848e2b9244ac04106f5224e0728aeb0d6621ca288c511167a1432421cf0d1d2a210a448c38d09a5223602083c10ee91e1e74c878691171dbc788488991de23d40a0465f8376197a43cc35d10f1221e2ad88858ab20ffa440c04715c121f602384f490f70c7426948798672050c050828690ef18241424875897a182434f477d926e2bba27dc1410efa13ea439c7cf04611e463f78947126e1e44233417182fa05c2438c86d15be320c37c81d090df0ce415141e990da07a456e486d98ae042462c48119a9e358c40848698d6a279449148678e6638c23c3c7d10f0d1a7e2c5869e90c7213c4288140858308ac16083be83d307a40b486f919091da6576858d0ed20d0a430c1bd037e09a242fc1bb037209a242cc02f00560df242bc319039a2cf428847eb88de1faa42acae7110611da426cae710a611da425ce39076238ea424c1c91af2363217ece3905fa38ea423c03d005a04b2422c0850285210e3db8ef8908312dc0e3406f881e01bc20b483f832e05ea17ac72f05ea061c348817308763aaa0e4c72f039107ee39781fa87ff1cbc1ff41d58e5e07522e1c72f0b85068e39781a283d71cbc0f545618e5e15820ffc72f03fd20be30d81850a0e2dd4284482d95121b623d0c71b0f4120ae32e8345057520a644f8504904f294c51944dd80be016c36d84dc904b037c02b837690472b9c36c888f08a1013e024804f0531208657186b50669207e4fd87c2903b060c29f850e8a9b186c13f454b8a9615340a14819866e281c2688508902b2b8c35a889f022d204e71c89311c7520461808d788dbb153436e46058c0a13da406c6ab1262137a35cc51d0ec113a635c84e8825304a457646dd8a961b723b5c705091104a63b581288fdb2bb44c687ec901705943b04809855a0a9c57d4807802e0044134480595ca0aa40c8876090072bac1db8b1902cd200642b8859028119e657585bb00ba0eb2082c1050cf11ffe2de855d145d1ff62dd82888ff72bc43f784a68f47187c30384aa82b31e8c0ac472f9b360b546cc41618e5e05843fc8d1282c3058469547f99a3a347c6858b4d1a111fde574804701fe0df42d085911455023613f808d05011fd638c8ade8fe7187c2e784aa8997090426587148fe32d3c13e4327864e13923ddca890de90a2631582888e5b2bac526892d09bd0ade15b8af08e531ca439681408447088c10f8afa80e727dc1688a8680d7050c19c80a100d601cc3dd80cc80c72ba4239831d0071017e031805f15bd0cbe1978aee8f8f1f1c07e47ef92a22bba3f6c8cb0b191fae23c8afa8fd30a1459182868fab35bc1628d70882b2bb420a8b23082d1f1e0238ae88b6b16d46ad8d668be3042427745ef8a1a078c0ee80370689083e10785f083db083c2f741c9839207b2397c1611a5917c639785f08f5f1cbc77f443d85ea3a4475541fb84021a440b98187087907d60fa869103f638823ccc1f51c391cce0fa8e1a85eb0bd439942099d5e082234dc63115c916f62de8aeb14ae1a6a16ac2d515c11d1600a87c68e7303ac3d7470181da2804030831f09f51b3638c870086bf0d7c1ee86cc8013294400441639192058a395c62b0e891136573889f08991c2657286310e1d06060c08ae08deb1bd457846ef81e21c2236ac7191136)))) (q (q (ReplayFast.packedGroup 6 0xd221e6c3cd101120ee7348e7e800b0eec0024835969e0a6a410c281166e0a0a40cc2f91a9d1f9640c8a2c8fc31fac35347cd913e1f323e7c2f90aa91efe2c287a188a607e23b5c88708951cf63858a2e8e733864716473591560a72397ce4303e639a22b3c56703e51ca6441884c82ab347468f823902aa0452378c24515c91bbe01d81dc8dc72a5454346d39b1a072235fc14304560012049c093011d1ae6574804107820df235bc587035d1a9e3538ae88d532ba41a687be8c0b0b4c30245af8b5e07ca353c4d3162a0dfa261c609030a166c261850886a30d441ff46a58b3622d2349c04715b91a4639481410d5e03f2344c16d03ad183e382860e8d0f227c21b8b9908a1100620081ff089619c62218e0c81ab2b7c5718aeb01aa1ad44f2876a8c53156c225462395e22a643f04047808e2b82300c17307ee39dc220857a87db02bc0a1437586ea07e41f684528bdf38e43358e3a89d32bbc4f284e88b9b2b9c43188548b67123c23784628b63232439345af9c4a2bac5748e0f08861afa230c487139211822d4c7190e4a22fa2d1c6b301f9167624389c908c5164e46486008af3101c0d740d581aa2baa2b6c24902c515a667b82008acf38945758e191c5a1672254c9e90951158649986f08abb03cc354451b8d5e1f1a286c7ed0251045641a883b0291043e56f8aeb021e045441044e582f2132a26dc8c90c05122e318862b0945122656f889f0ce110ee11583e385aa0212162cd6f058a35c2199c38f0dde1a9c170cb8f091509ae3f3821f93be2702090cae315d61ad444f89e5066a048408a806083571a943498140821f2b7c57589e515c61ad4244810f01ab018406a416382f2136a088c19109b104360c2821e81b723cc3d040d595d62b8c35a89e502221b4a026c89108d100d601a804c8193249c0a44047808e2b9a062c6b30f8d02fe2c981f881770de41be80c50fc9011e2ae856705c2061410f856d008e04242b5871915be06ac38f856f0176214c3b1849f04d62b9457480bf09fd02ee574855d0ace0b840c2821f0ada011c084856b0e322b7c0d5871f0ade036c57780bb0de6193c1708ae50aba159c0c2821f01aa011c123856d0e322b7c0d5871f0b7a04342b3855d0ada13fc0648332821b128c31885ab0b5a04341f140db89ea2a1c24f851304d62b9405fc4cb0a3a14f4122873d0ec20ce401d885906ed02ee57782e115ca15742b38185043e0354023872105a2216c123871915be06ac38f871d08762ba42ae856705c2061410f80bf008e1c84168856d0ad606ac392856f0c1213fc1ef816301920cf424384d300720de405d803b0c4502fe1708ae5008e1c8416882470ada04242b5871915be06ac392871f030a159c2ae846108be06a424380bf08f2036c19e88c9116a143446086870946202416f86310a3a0a8221dc4a30c6216ac575806111b21ce41f1c50d0a1214741308760843f187c54a850881ab011c38c8adf05c20614390871d0e3e06ac123885b05a2087c1708ae5008e216c12381ab0e3a06142b3855d0c1213fc06480d4843f2bbc57285670aba15b42d585a30b522bac06a806111b2187c30b86110e72128c10f850d0c621ae2023c04711060b8442984ee85eb0b54277404785c2011c49b8aee8403225c43686b683f70f8c44b886d05e9061e1f1886d112e07ea0b9c3e310da225c39782010d2205cc0c3843b1d49119634486e284531a24114437587c621b444b872f06e9112e1f18568838b225c436872f03890f6e436889707b510161f185cc85ef0f8c17b43f387c621b444b872f07e507ae436889703d5100643688970ac10dce436889706e50fde1f1889710da1cbc200403390da00ca1a8c86d112e0fda181c86d112e1cd20f8c86d112e07c20e8c86d03a105a6436816885f3225c18142f3912e16ba005c897001635046ab425187c6225c436872f0af10576344815c83f31a2417941f387c63962068c8971a7d022e44b8d3c80cb0f8c72d40478b460b840c2855d0ade022c16a81dd0ace15b42b58ae90076034417081850aba15bc04582d503ba2ba402381e30ada15ac123885b10ba2b9406a861f0c2e182430881f315c60194513819b0cc61acc41f406595de0b84572818505aa091c42d885d01aa182430f84a30c6215ac2b7856d0aba078c30b861103e6186c2b385bd155616ac2d48aeb043e01842258a3300ca21fc447810d146a2844232858c80cb14342f7851d00c9034606883510c3e18241288615093e14344588a0314022b8c28c85ef0a3a0be2068c2e1030a15742b787130ace15b40fc89f70a1a142406885a90a3217bc28e861715ca087c032844a85f32b943c782f902da2b7c057829a86a3142428986150bd6092c124813f0a3613920fcc4f50a2601b41a2406580ca0a720f9cae5116216cc0fc81f30946087c31882a081ab2ba42b3855d0ada16f42848513050a09fc0f0835101aa087c3278405090e16c43e786288117022c577483f8b562baa27ac61f0c12127a1a8c4d3007202ec19c421f854e2ba43f5803906a1079e44081dc814f0b2c10f81e28117022c379864f05c211dc5728247030a159c2ae856d0b7a029c19985ad021a143406885190a3a13d415582a703cd13d639d8450821b2b8c42d885d15d601844fb8a95094628cc5558aa91472284430182d1113a224c35989270cd6) (q (ReplayFast.packedGroup 6 0x1ea427040c38c1a1dfa002cadd15ce00140618ae108ae10cc353888302122ba42de84ef08a2091c429884f10a205b406580611185032e572862b08ae2dc432180d915d616ec3a283bb15c6223456f80dd01be04f42388635032e04cc14c80d3015e0efc158839a81870014573810915d216f406c8ae111860d6c32184330d4e032c572862b048a030c47b88f104162b842de88c306b6001421986a701860e4c57282450c562b9c0848aef041a2b842de88c306b6001421980c311e223dc57282450c562dc43218ae915ce036406e80df0c6a0a4c2cd82d1117e05b41c8429395c22ba412283f4841b2b7c44f89e5086e0b3408780b31682083414c420b95c62d0410382a10c6e0b441fa420790120f4c1e640c395ca09143158ae10b7a230c1ad800508661a9c0658b710c862b9c0848ae901b22bac2dd874507822b8c1e6813d15be227c22882d5018504f65728471032e1d82095c61f0b19047616082bf077d0406010807d815e01f2002cae715de2b84002812a81832b94171825a800b1bdc57485bd02622a940028ae5048a220c31588c311ee23c443188e5066a2b7c3e48207103d00165748131154a2b9412286f7110618ac5b886430b7a03645758b5f0b7616941a6838d15c60b5c44688c315be201409e80c111aa20241a1833d0ec2264c08e81650a3a00141cd8293015e1ed41c086fd0e3a0402103c255101504f639288fd11f61732095cae715de2b840958561040e2b945708aef15ce04ac1228ae9026218ac5b886430b7a0364461835b11ee23c41058a950bc227dc2cd82d100e6151c3c7813d147228d40b68899113e0ecc56f839108e623b2105cae115d22b9412283f4840f2b8c572862b168209140cf85a716e2190c57485bd01b2230c1ad88f711e203044048afb0f661d8415085ff15be05b4103820b0e321e3c22886c705a20b543bf8283008618d21c8cae515d21a9c1bc8039019600ec1e68761046a14a40cb82330fbd0306574846f08ce030435343858ec20a7405982cc82572b941228ae115d204c43158b710c862b9c57785bd01b22bac2dd85a5069a0e3457182d70a3216f45708aeb11860e34574834d16e21d142d28ae5048a18ac32180d9086a23f447d86a707820f341fa8ae9069a1a9c1c887250b762b8c2cd82d10f1e0e14216812b0e76107c01d88b715bd146646a846708de202428c85e10ba227dc2a38a39146a10a456f87610a3a213228cc3f515d110a644f8719086e114453a82d510fe12a414183b30c9e0d0a094c0f501de04a2149caeb0b4a2b94122862b100a1d841cd8523015e0a4c3bf438d95d20d341c684290d4d0fd625b884d0c12146409940c395d2166c35c80c2826312dc352411587ea347206bcf190dba3c6a061c1850c1201b444b40919a3a045468f407195ca2b7c2d28b5f0b6e16f4574825b0162168428e8191046a04c40208071012208ac0a186bf0d4e035c06145a195ca2b7c574815104b602c41cc8191046a04c42d080710ecd16763d78f1105b63c942fd86b687d32ba423e859d071a1a9a0d5c3e90d91038e39080e303550b5e4e482d683eb170c0fa41a3834607d2202c5c30b8907be0d185c482bb05740f741d982ba0762032c0650809208e0328e6e82c3019473640d182c203420eacd9303a9022e694808a90032e4441145a9821216a2346c8010d19224e12384ee911b237c573485984822162343c68715cd036e49e80da8b2724d42c94829911a2ba2164c7250591029e0538ae08d971b2c57541e78b42079a3fdc7fb15e120460718892901b2034575477b90522b8a3a2c0110e891c0607587008c0b008400e877a8b3f167c3024159939e05623ffc3370ffd0d7e25c835e8dab1b5456f478790222b92344ce830f0d04ae344812a916f02c409f48258ab6112c735454185aa01b21acc3590a8102ae04d834a81270374055809287ff23ac3db41b5836a06cc09f430386060ffa2a0c1b510490b8656e82e1071e21942a0414795be051c45b48f991e628a247ac29900d20a8216bc47d05ae1672477cd790aad23561ef88d49023356c40848ed942228342c643cd879a0ce2475ce9511d339d473f43db95d20d3447440d595c62b7c44f80d486672b7c079833283930f6c0e448e987be11cc02644ed86ba183403543978e0613b2170cadf071e0b841cb46a38c121a8a473c2f90aa509ae4e4871b04d523962528b9509dd238e201883e83e739140f948e182da129246fc7190d0d08a63b7822891bb0b7c33e48db95c6342c11281fe91ab11cc23348d38df61b1a229cc9b029a32620fcc2d90b0a057422981ef03f2073a44dc89b09e10cd6441872709dd04060a08101066915662ac83fe91a30f9420048a78082229a467c2e302552336479888691971ebc78848c7924e0f441ff81550ab31f3c2ac48139c1e2ba45758e25088618a23d6c6970dfd032671c8e3b102603223a3c1f30f5a1d1a462ce2d107d230e4438a2d066e21b2460cae5060235e213fc5e50ba209fa45fc10903ad067e57282dd033d22c66c881d48a973c642a58f1a8c0b190c23c8604915718d43bf489d823a163244bc4b7068a13fa43bc18510ed0e9e40283a69123349c0454385870a0de2443ca2d175228a21ccc399145d21f61dd842090db12dc45a485982f21c521fac3f51a3d21362cd84fe907f390c0f94385870a) (ReplayFast.packedGroup 6 0xc9e1b4813f09920c3a140c0a1050109f6050827c861f0c3c193442386460ae20d3caed0c26108c0d348a786220d8243dc5910ee9067e5728245033d21be12288090509026618a80990615213610b802d033920e65a28210906704243928466875f2bac2dd805d075e19e2418c86f15c91a4e54a869290172ba42c4887a8fcb3d6416047e18c6a1f7e19487fc823b08ac08e87d7814220823e2c61f0c1a12aa3d4c2e315c91e1e4cc899d15f9174e57483c1114d0fce57585ab06560eb20b9c3f30af605cc2208e608b07174c0a1430d861a0c9a147c14306320a3a28ec7a10b0614742c247839d2e1eda3bfc63d027d0c9657282e30e110166401830500a601640a18325027d0f5e018802b02590f3e16a809b0cbe1c4a03dc03f00f5081e15482ab040e0f3c1eb81428edb050c115832910051d7e57186270286063c3af47678612050a387ce75030d182e42981410c161f2434746dd913222841d946cb85960a121a3c185068d0a5614a8af0875f2d841d7441195da1db420846c985aa091c277406795be04fc238805900cd117e1a2811182860ce4088404b8092012c22f469180c21a42360c34d15d11ade0f485991a2622443c3469395e224f424f434b830a06e40dd8b47045e186c34981bb037208bc20483150696197a349c509068e11ac23880aa869711c41a545a595ca0e2c19c85a48607356c181465b95be02c44674593896a0d1434f422d88d6164a047c00d045a026c047423984722b822cecae5027e0e2c0cb82a08aaf220c30d80a105aa1f5a0eecae105aa06140ee4373848e214c41042f98442015410942c986c60b22160cf050b3907260f485991a26224424e82f9058235141b981c90cb6155a343c019003600741cd4659858e101a2f3c65f0b22160214ac62b0529174e1a283290a6914fe0c1853f0a1517165788a950b8906be77c8f25035d1716305849e843f24cc10f4537865214da2e1c49f0946091c384423384660a622dcc2d1093d04761dd83c1023916de19483bb0771169605687b2843706dc0bac62704350476161811c829b05d41948142828f2b7c0a3814c8b43053c1684171848205c2241c485172a120a2c9c13f071605c20dec1bd027e016c145454f8e4e13ba04ec0b70139151e02a8304813b027429645298f8a2bc2291c05b0715147616d8f2085630ac41df451985c60a2a0d7c1af080e0b1e78282db0d8106f60df81bc85870b1c16181428493092432c45018fce2702113c22709b102d605a833889ff2b94315819905311396572862b0e1d136e0c7853f0a5d131624a88b2837b06f409f44a9954a1f243e186f71106059412a82a0893713bc5ca84a48903220c39284ee88fb35e40ea444d89a228a20a6c14d028510a67238064883f1f94514441b91b21b2a1facaeb1c4a110c46240bb845e02ea1f4c26510720eca1edc72710a9073e2c581850c36144a0aec15d039d0c1e2578b9f060d0f4e12388530a0100165708005097a162c45a43cd8c12126a1e3c2450f050e4e6ad81c8866703c419942ff8e620bfa1c0ce9504110dde3cc8e30865b3a5c10442fb99360cb464c42e183721392118c05906ed0016349800483fb2bac3558931046107660ec81fc852f2b9c4298883090109d67078ae9107e07cc71c8e3b118e156a12dc83110662bf20d5c9f90b2504f6441844c820b0414571410382d2127207fce4702c1032e73a8570817711cc45d407184d209d2026cefb1e1a3c9c2c382d903b20e040fe400595ba2bbc0028ae1079a2b9c05d83cd13ee16f45738aeb0b762b8c5178a3514722b84574859b110e16942db8aef15ba0d34572862b000a167c378829700e2179c29185d30b521d8456f8393086e216c42e87e707b6013423e842880e32bac2dd8ae315ba1bc41e689f70b7a2b9c5178a3514722b84574859b110e2bbc54a8ae50c5600143c187ed00e21c6444f80cb0b762b8c44f87190de22a54572862b0f062ba41a681ab0b6e16942cf82970b7a1d8409e843708a205941f4885b14ea21fc45e876909520eca065c43708a229d443f84a907661634464807301fe040c08b82e080e32bac5748ae50b6e1694570859b0b3e0a5c378862b15be1d840cb800515d62b7437883cd15ce2b943158ae915c2166c56f8805092a0d340d5859f0b6e169423880710b6620243b0851d09fd02ee54a89f715ca0914574859f07a618ac2de88870b3628bc1ad88f705a201cc1e383d3152a01cc5558aa9146a28e41fa83d305a22b941228ae90b3e158431580cb0bce133429184cf08e21d8420d82ad054e125c05d803b027e096c0b6878e81970f4c54a807315560b4451a8a3915ca091431589f70f061e3c44c82bd0766273c4eb854f0b1a1da450782fb0fa6032c28643f595be1c6444f89e50d6a13121e3cae30b4e16e45a0819f078e1c240b6878e878f2ba415682070fc1032e1e380ca852f0ab415386a880e32b7c2de888716be27dc47e88fb05a21e3c0b68071027e0164033829687a723c426d43cd85262b921c9cadd0e321a1a1c8c209041d00162b58004871b3bec7868f270b0e0b640ae81cf07031e842c282db1e410b066a28d4d0aa6230215fce851d3107e679081f8852712dc304877e841b214c38f885484172b9431582450efe09bc3b040d99a8a0dcc442865b0605034e5728359027e030612780c08197))) (q (ReplayFast.packedGroup 6 0x6dc36842818c360a02100c20115c1126e40e8b5b0a7d120e570803b0e8103d657680ef01ea099449b84e689030c0457241a18c120684578447b81a205dc67b446d866e2912235c84f09510f361e68af0839f073c578443b802a16920a3c79d028d06f60de8ae28417082c578426b926609aa211c2450d89019e0338ade80eb131c03a40b981722ba20f8c1f10d6d022657281910ec2022429743db87b62b9a071c0e701c5108642986cc85f31464571424b85f22b8a047c24b011d0fce2408ae6827b04f4573420d841a2b9a094c0f70251030e0618af087c72bc42558ba7093d0f2e5428af082e313040b8438f89062b7a149c29315e10d5649c860e80b301647454323803a006411c431b8046007c11c42a395ce214c441849a8407059410184fc845305b414c41e39de208a201cc50f0072078a143c54d079e01aa141c0db15d509f60c2827c84c72ba4020826280fb20143438ae500fa0e6a13ec59b081509ee3168ae084e313dc57642638782194a12fc15708f508b6547882c83cf15a457041cf8c621cac5d584a6836316e457841a9842e21344224007800e2ba20c0c7d30f821a3a0bccae7113e0b443c7414d95ce214c42a41198c36046208dcae710a60f6a08cc315068d019e24a806682233c847ac8578820f14d45a18530819f228409b40bd88ea11b411140a38c4a0a6a04cc16d05c61b9c56f40878552087426c4085855206c203fc1850c361fc42a6407b855609f203cc4b502860d1418d81ce80eb193431583c680b33a342128682804f2b7c1c781490e061212003c00715be3cb41ab893715da11cc57287ef0b120c7456e802715c62b9c38c889f15c2223421b8521048e216c16a861b01aa0d7403785d30172050a013c94d126e1fbc5d3800715be009c4fb8079029e2bb418e8f2d0b120d5c2398ae515ce01ec12388530c361054207806f0c9e026c235822d0c7a028c03f807500b101fe79683570c7a028c1978add0e2e16242398ae50dce05b4031874301320ce4440815704f6098c05987790f2e108a03dcae715da0c742c486510f46126c207841700de2b840ee82d5008206040a18185013602f41e5822c80f324dc013800715ca2e9c3f7894d1e5a27dc56f835715da11cc576831d1e5a162457382d10f46126c328840f082e01bc57081dd05aa026c020803b045a0db423587550c7901d60db8ae080b30f8c3b3402795ce2b744a6893715da0c747968589000e2b7c4a3835708e61fbc38c80590c3615cc2bb840f0352026c235814f004e0b440ee84ee800f251c79683570fde24dc576847311762b9c2b185730c9a2e9c02c89f700ea251c79683570fde24dc5768473117615f418e861b081e01bc04d800704be09c4129807b019e04443c84007928e24dc57684730c361fbc18e806f081e10547968357117615f42b18573000e095c28980bd0072079203ac853152e12aa02ccaed063a186c037808280731c4c043400793ee2b744a7894d128e3cb41ab87ef126e2bb423988bb15ce15f42b585630ae619143258ae5174e079c796857d0ad6158c2b986450c960d5c576847315ca1114084800705560aa410380390996054c2388ae1062218f43bb8041082a028c19c403995d60c1402984210671001e22289f71e5a2b9c2be856b0ac61914325835715ca001c08484451e5a2b9c2be856b0ac615cc1ab847315ca0284591828500b201fc1428f2d06ae11cc572807500f211c41878311007201aa03fc07f02da0b8c08d88bf15c6216c0a6832280ff0284591828500b20424796835708e62b941518119033a0534191815308e202141f9400786aa0a0c14387c510b60b440038f2d06ae0444030810908e61acc3328ae1110205e421d8378800f2bac0038aeb1e5a01d44538470800f001c16f811b00fd001e5758ae50546041c08c80af060a0efc003822a83cf1e44178849515d602ac0f38f2d06ae2bb423982ab0552081c2f88f2d06ae2bb4239815315da2b8427587748be31c9c26541e7819e294c05c81e713ee2b9c0a9885b0e9e1f14142806b02fe2b820f3c1410e4e01840a786b3104e03f427c8ae103ce0cbc0bc877e89d72bb401d8041027e0ce4188863d01461052265c14100c213ac02f84cb01f913ae05c837b0286220401b80fd0d66084a265c88106f501fe1df8304800f01fc003443b862211c21f9c31106150c8e52981410d66204404283b1116d053679688a708e22164570405981ba3cb41ab8aeb00b20534575810902da046c290843b06090536151811907e61a1c1d6814d08e10166575807500f208ac02c411195ca2b8c1718519023208d2067c8b31e5901ee4a7894d128e3cb41ab87ef126e2bb423988bb0afa158c2b986450c962b945d3807b117a1e4408c811b046901ee06782d51e5a2b9c2be856b0ac615cc1ab8aed08e617c4222810910b60b4408880610d6602e445b8ae1018a0de40ef831100f622e2088cf2d06ae0fcc2658470819f1e44178848f092a2bac52980b9019e3cb42be84ca819f1d3c0a18157019e1b1c57040cf827e0c4431e841509a60cbc406832309d602cc0a18ae5100a08d4312851f05be2bec06781108e9f00e401a874e917b048c08f8234916f0dec182888100c2199205ccaed062e108405c841491672b9457182e30a32047c11a44f78622103a15dc4b50cfa0aea264c64509ed) (q (ReplayFast.packedGroup 6 0x2b7c64186f900650fa63e786810aa1096e4c7825b07d10ace16f82b3015e0a7a38ac3bf10051bfe24e87ce8dd735643e7421b8b5a086a285c50f16b6142a1d9cae51ab60c046b1847c860f02cc1838aef019e0eca0b4c1691122022c3fc81028dd31b44689808b19ee040a307c2f30c1d068e2a985550b6a1c340d141619c920582373ce491045019672480648897391c41141eb83d6112a2e3c7990b8d1b8e3cc8e328dc31ccc2e346d38e6638ca0eacd7b03a916666bd86d288f711ec6a9400b88f6002a068c0d11aa115560688d528aa7034400542018402154a2a8c2010aa914fe1008d4e83d307a42a8453d83d216620b4c1690aa1063e0c78ae289f714fc575443b911213ea1c9c019087507c60f8839282c706e40b1401f803e14f2281c50315e1085612082148dbf21f45744423896e108a071c0e501c506560d981948157037405544d580be05b4092847e8987135457140118022130a076c9ff01d900d606f80348d77187c35d460f8b6a183a0d1c8b10345183e30781a28db713444fb81cc8b832b946ad83010b811b460b485988d9b1a6c27444dd95ca356c18084dc820f12d408346c78c3e18241e546c58fce28ca1ebc3d7108e076a35bc93715dd0f8604f809d0691064e0d98193043106560ca817a81570f84055458595be12542c2408f8026023a356c34d11a91a56537878e8cb7162c32f85808bcf119c2f184628b0b2b7c02e865a8a3b3bc477c86c30b0e0b6428e815c800b2b8400285e684132b8c2dd81990b0a0b8c02e883883c72b8c1718694819739d45778ef11cd639fc74d81ed03c6082406584411d29032e730857501951a4e56f86ad113e0dba1fac3f50e8e20fa14acaf10c1212dc1228294826b23cc3d383df026a2702347ca010791156e32684c70bf107ce41f81f31146156a2c2cae300ba16ec2c2468386561ff2261c0150626130a30cc86315cd13261f083eb0fb62bb223ac61905a611d4264467386ae19342c044d5836e008c00f801b0b5a1d7a0b1c4d502c519c6573885b086d19be64d8c990f621e3417e4665855e2b92330c5bd0b5a221a31dc359027d067641c819c8c63389457585c70b9619c4399462d8632050a14dc29b0d4d106e575869100c2106a2eec6b50bb908ce34d82328c3b27dc1e444d395d61254269460f8e1a22c22f8c7cd15c5172642d8ae68a7b0064010806a83cf079c2aa44cf90fe223c57e425f84be0162160c2c11d15041e194853d020d0f9e57683e70c75092626782488a07182425b85028b8f171c2e488a31c61062e0c58ade893b07a424e45dd93ca1e4a258c1990961174e321864915f5161657181990ea51576499879e8a9f344c44841818efa122a076c0e501d203b442d81808a8f1a6c3f785dd0ff515163d9873489e7215c19c44dd9ace35f20a2c145083a033226bcd1d1a3e20dc41e8afc86a335141808350890b03bc078855c8393342c5718ae119ee0722176c61f0fe60bb437a422988fe12140598228831f2b940cc884d09ca13fc034818e868f38943cc8e310b8e1b8417b81611d0617a42f685f31d321f443b78f111e4a161c16c81d90f4216147908f0d1df21edc74a83471cfd134e575832b0cf112c657185bb033901c60388af0895713442af88a8893f2bac11585bb0a8e14fa0b3c22b0652059a12bc6f304ad115619b8308882328e444789cd151e12c21cbca4b146a28ba1c7c8f30ca90d1e70b834686df19cc56f4317862e1a9a1b3c54f15e10d1e1fa8e6885831e1c746429b87760f0403541c9844a0722141c69b0fe509c619b8589145d09764a7866e84b3134c2438ae906fa220427942578f2a26441cb425382da0b8c2a28ade842b05f438a41e1898e16e20dfcaef1cea110473f8e991d2a1f443db820f0581069e2fd838c804b069c5768ae9004a162426b8ae30482090c5738731048e2b840db8add037e0e2c01d81dd097e06f414141bf95ba2b8449e824706260d1c27a8aef06de280c13541a7804a186c574864115c1009626b8ae315d20904121825d048a091c4fb8025027e1a4c5768473062208bc5708591036e0c2405c81a70c3e09c4037825306ce050a0d3c24707c62bba012c025128e2bba012c9f7048a2b9c123849f152a135c5748ae30e622a24547861f094e0904121825d169e16b40cc8057034e2b8c02d8aeb004a1b6c02f8ae915da1a6c0df8ae10b222b743ba84ab0daa07dc14d80b315de0e3c55586d90cd6292447984dc834f2b8c0cc85ad15d22bb423981bf0482090c12e82470516085417284bf05aa2b840f0859100761b1c13d866108aa095c0d38258843b2b842c8821d03bd096620e822284af095c12c841089af091c216448386260d1a1b7c24715ba0dbc3828aee85f32b84574803b09061dc426b405795c606fc02b82f88b8b00840118aeb069e08ac19485ab100516961ef861c89f7050446c84fa8a9f27dc2d24307860e2bba0d4c54f15cd063e0d4818f028516e62c8834f0dbd0dae57889370b8900d61b580348b4b2a5c1f1457386ae179a0a3cc9b028e32622b5caf10c0e12dc14a429d81660a722b4c62b096e1e2a29fc6eb028514d638484ac8a330c6c37f44fd906a0a6227bc7b70197032c74b41ab91e206aa275c93713ee1b8a26cc3b30f0e10420e7c62b039d132e57185ad0dd113064408ae88957077c01282128953) (ReplayFast.packedGroup 6 0x6400e862715c6294c0a98d09007a00fc016802b1a8a032c0b18ae10e26006400e812f0c4e2b8c529807702a600f401f823f005a00ac6428adf038e1acc282820302da04b40248aef126e01fc44385290afe15bc32f837d0d360a4203fcd4515c22b8c52981771cbe0d2c30d822300fd05de1918cf702d2342408188191ab6358c6c28301109214c470c81770aaa10e445886e304223bc42a985b503ea171c0b58f5908a6006c00c819515de39d42208e830bb63a6456e8c6d03da15840e28ea1107e1f44734876f1cfe3a543db8ef91e261b0c2fd82c70af1058e576816308162ba2065ccf702ee32140b485550646040c40c84391b0a22c42a985b503ea04246ad8d63060221242e385311c321b8c0b58f5915be114c00d8019032a075c0b6812d00922bbc73a8add18da071441f86e71d0617a40d78ae115be114c642801b003206541918cf702c6102c30d8e0d0a1207ac18a865f1e5a032a0d7caed1cbe158422089371cd23a8474c86151cfe0e443e88f051de23a543b782db1e221edc2f981ae853304240a68adc8523025429542238812107a0e3c85d05a2066c00081b908e1058e52988870afe1dd208dca530c1221dc148842b037228a45738a53049a065c3158a03140229dc5368a7909a21c9c08d878f035205b416a876515c215b40b182990d4602cc327849102820184359856511862ba4331831f038e1d7419e41358f0a04d20e1c01915c200743138ae303860cdc1118a531459054e26880970e26157c19b8a2a812f13442bb8a2880ef04bc01f802b15be0d6c03b803f0866194a03bc1530bce1c4c1be8077012e11c20a9c02b025e2b841ad88f711e22ba401f860302a601842cd8add02122b9c1bd8775085e2bb41e682d1078a0f5c3c7460395be0d6c570847115d2166c189837c8bcf13442af833707910f5e059816d07ad04be2f381da805700ac09781db0bcf00c4570412f805a00f409740318b362ba2015c02b006204ba28cc551110a383c57486290a3207fa2dbc5bd0b5628a20c5c89f031515a61a285108ab31adc543439195de39d42208e7f1d323a541c8453195ca356c18085588a5b0c0442445139a8a1caa1c1c31d0705128e1fa8ae887972a241e541078b56041a232ce191c4a159c7168e690dce3a142f481ed1d323a6c2208e771cfd0a7e0b6829e88bf1ec411c44499c2e1b4a002c00515d11076059808e849f12743e788851c462bac314866f03fd04f65738853027900165728aeb08921adc002870111b22bba002cae50c5616241ab84c70c9a000435b841d0ce62b84002885f049e1a82224c07515d910760238adc87db1b94239833c86cb386420141a78f5e3c440d343498a5a2de429843298aa21f3c3d8811485e716ec02e84950b6d08c657283ed1061088e570858b0e25074e57081b70b220c220dfc5910ce503260648ae908862baa0cac84b15d105ae21481e300c9043638c865115c6227c0eb40bd8e3221fc44d40a995da088c05e841d082500de01b8aee811b022c67b403795c2043457586c115d22b7438c8adf006e214c5728247011a02ac239859b030a188430d831d0dbe1974289833905020d12046c10d1c4a383c4298ae5060236146ad8d4515ba1c64642824702121ccc01b885b0e4e0004574808d15d62b7c572858502d502361a48d4d1ac6212470b8e2d0da2034426e88b110ce16bc3738adf15d6110c17985c103ea1b84214849501521b044a6871f1d422bb472f8441152a232473485db03023a14402819505ae167c2f3833d08de193c0c28609011a0dcc15582ad037d070615587d6837f112427d41959e5a3d640df416b95d61254572835903320ebc2698656821b02a456e885b0e4e1c7c42e80610792284430140a995d2216c56e8727129a000438c8adf0e3e2b9442e82470b360614054841911b22b8c38087a906b206540cc80d3105e04fc576823302d60434363863e82d7128c0cc823281532ba4575844310a6351456e8719190a1b4406884dd05e617046c288b103ea383c3708e2510ce10a4399834d15be12542cd8ef110b61c9c4a6871f006e3a840848ae5048e05ac0108425055607045768e5f01fe11947ac82d7015105ae5728aeb0412110c24a8e25030a166c4a6834503a6008c194868f06321afc2de8507105e05ac514861f1139074e6a286d101a2137417985c1116207d4370886708523bc457281c102862bb472f8569088203fc7ac8464815329bc304886d01520dca0e0c339030a0a0443c80ab08be20ac0e081d306ca08c2347c0210046103427d44658bb617b416d8f2d08ca1dbc3e88e991cea3a0a1a4cd090dd1084607f816103c7228c716403795ba00dc571885d10b61c6438f8adf08321a1c5744037806e2b7438c8adf0d0e2ba201bc85b04222b940cc803705c62b7c38c8adc806f217442d8061140228a42de868f066e253446c870101ce066c572803715ba1c6456f81e3007e0df41a48b6315d108463938adc806f00dc01582108e671c9456e4535867220c405985348a4f16f45298ae305c60664028819c8337066c32a44d38652149c29287bc802f2ba42cd8774802b2bac00b80150d32134a279c2ab068a13ca288c4b50a210776570858b03b907a6123816d03ad022e0f4889101161fe424e419d833a2b8a398c8251cfd1cae47388490b321bae18086ea8e2f))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc57283011a9a356c6b18849044611d47078ae91d422bac684849d01ee39a473f84910fa2083c089816f1d163a34212899f05fa2b8c7458e8d133e266c0488add1ab636147118d090246064438c812082df2b8c7308ea1002e36145748aef1cea383c56e8ae70c9a3424636849d15ca0c046a2808d1a9a356c6b1884901ee39a473f81130a7a034438688b104461244307855f05ee11d43e8820f15d60f946428719113e05bc09043e59a1231b424e8ae315ca0c046ad8d851cc2351457080d5024615ec2b8824e865334245718c6d15ba1ee40898597006509d67118e0f011a35346b188491c2e38b45758d0915c620fc13a866f006506466368add15be32142cb817282432bac5718a53086e2174090416f8e061e542ee41239df6136c08fcf050bee3c34793843902ba196405f41139c462bac6a287b90f063a2c74684250ae2267c4cd82fd012216d207bce231c1e385c7168ae50602356c5758d4504ea2b8206fcefb09b60b6c28c40d595ca0c046ad8d4518da2b742988885019b1a5c2a8832901ee0f9205dccf70aa1005e5708aef15ce14b45768add15d22b8c06a8ae505c216442398357083e22ec39180bb0376037c01a842f007605bc0918113023e005c1bc843f040e0fc41fc83fb019a0dcc0a185470321035656f87190ce203520c8c191082d16d629886288637388c716827515d5093e68485b50636093a2dace2315d6342457186290f5a093a2cbc45306a6097a2c9c4db0a3313f428c42bb857633dc100458f9c1e07fa026cf05009914b65748ae115da12c630d8640850f162c0c2861b05aa0a1a03dc72300f509a6134825e857714b457241458bda12c208cc3df084501ee20f858b0c0a0b8408c81850c3602ac32f813f006a164c19c80af014201ec1658145057514ce2ed8532871b17dc1c6453383da0e0429945838bda1f4444587b90b0511ee23d870c8b0b027c18b45839e4a3be478681108aff39a47928e7f1086044626981108a673c1477882db0a650ac620184a31cd1089e1df82b1044d15e61bb85268aef12ec2dd865d0d321f7226fc66b09bd15be72f856280132aac00445639c4639d45778e17044638b423a84570bda39a42f9883f089608ec064815d04be158a0bbcaeb15be00540bb404d8bee01320fcc88b1e4a161c2ed87b90bda3be427e8f0d03f1153e2a7808a8adb3cb42c3445f8f9e117c1f445658e621ee21eac3d503c5149e1ea816a84d309a42b8421985c608840288527012e08622a9c5db057e07b42a94519889614622a7c6810a9d12c6269857b096214722b1c689017d12c677c84b08abf383c370445788ea39fc2f684570aa717cc3e8844b111614660ae8f250a3114fe2f687d10a6717cc445844b1e4a076428cc587017d07ee1fb8e9703f510f674a843c89fb1ebc2fa44db8f5e3c4a269c76f0be912c63b78f1289233a1474d44759d06177a22bce831d35113e2a985b488973d642fe44399eb2165a05fcf59017d063e2dd818e8867134c57242ed8d36173c176442f801a234a09ac7250269096e4c5825a8327064c571418b83162b7a03fc07f15c50bce1a682f2872700341c9411b87ba046a20bc4fd15c90ace1598ae4817b02f45734201882e080220fc58f08e9085625d821481c723dc0714417811614fa204c5330d76142a1faca5310d10fce1068654825f16ec09743d785ee176a1e6c4cd0d050e0e2cd8382839f251c0e7424d9cea05ca0bac05d15ca0b8c0ba80c195ca066406041758fc22b941e281990c5616ec0d9824d02e90f1631a8683027d063e57284b1031e016c31c40ad815a20c21c8c59b030a210218bcae908e60c5a1aac05b00fd0cf61aa833d04d5086e028821a8017002c2e0428b80be1ad4145436782da11aa158c2b10455078e22581e30dcd0d4e64d87ab19310d2e5298886867b213c1f943158c120a4414743079c46146457542c7863e1a9a14cce191c5a0fd2148c609103909a60648628847f35c43328d6e847b008c0108194819303bc07880c881f303dc07c80c88477006400d81948447383c06e421195e2214c1b341bf8b5a131c0df41c38386358a101c57b11b615c20dfc1b7037d075e25b886103ad07ae02f85bd103606720ebc5ad0b1219ca0bac8f502e9072e1ac8268838f09a421141c38a7e1a0440c41b9863a1a9a024c04915d906be57884c70c9a01c20bbcadf08e2161409f4163907e1b9a0a9c10909dd04be26d8582825b1254356411b86a618f2080c11b0f6d01265748473063a040402480630f121a9a08dc0591d29040618e860700dd037670b80768197100c0f9407f833216ec0ce40778dc60842024caed063a181c20b403f95da0c74303840e807b22ac578402d95ca0ce4384402b95ca0064080401d95c200740208ae8805321ec574401d80322b8400e812f0c4e2b8c01f802b00ee00a40168a530ac60cdc516402d88ae10cc1bd402995ce00ac149829900920a4c097807703861c4c015810915c200a400c801d0c4e2b8c5298153007a00fc11f802d15be037456e86f1029a01fc5718a5310ba216c53a8a7b14f228cc514857f0cbe00040a086b315d21dd4282801115da05b444c8a39146a0c1c096407f8f1e05b4096811b003200743138ae314a608ec11e88870c5615fc0dc856f15d2113c21581cb0bfe1faa024c29315c204bc03b81c30e26) (q (ReplayFast.packedGroup 6 0x2bac5738ae314a6227c38c801d021e2bba00ecadf15c6227c3c7400595ca2b9c5718aeb14a62b7400b8005152a27dc574840d016e2b8c5738aeb000a2ba456e801713ee103454a8ae514a605b400e824710ba216c435841900c22b842c88a33146a28e40c0880500562bbc49b81ab0dba0b4435987c710220ec401483e506f900765718ae7113e321444c88a102da3514636808d1a9a14f4068870d0766388c57580051c1e219c5748add002e27dc2068a95089e07d42af8d5b1ac62b941808a531a12156434d8ae101762b9c5718aeb000a2ba456e801715c22a544fb8ae5003a193403a84c715de06ac01c8a950d6e1fb432689f7081a042439380ed0a1a05245c6846101ea201c1f5831f008e15ca01cc03908ed02ee79688cd0c3a3a8451a8a3919ee127406688ef0a4e385c716801d048a00ac4028195107e0f546c281131cd62bbc2208aa9057a176c15f8f0505f6275c3e8820f1cea39fc3dc88cb071a15ec0b985710472045472f831707a2056205bc78f048e217442d841900c22b840c0880515de24dc0d582d10e4e1acc07e87c71022148408b875d07b200a4286403985c2071c0dd803b03b900761f18aee800b2ba40028ae715c62bac5298add003a00e45008a030e3e02dc42e82d100c21acc5168505035a04e43ec81a508da04ec22840b78f1e2b7201cc01d000a2b9c5718add15d6195447888f705a21e3a00ec0051e5a3bc4636853d1a8a0344046870d089e35341d981f50abe356c6b18ae506022b9c5718aeb14a62b7400b8e231a12227c642801d10ba216c5708cf700c210646c281850b36127406a844d14f221242058e1905320ddc2938e5f00ee39a4707811302de3a842b08aee803b2b8c573889f02da00147968ae515ba2bac01c84d10e3e3c1457081850b360bd405b82450c12167c315829110ee00ac38882ad008200740ed8497091e1dca05bcc6d0a7a3514068808d0e1a113c6a683b303ea157c13e8e5f05ee2b7400b8ae715c6227c64282db1de2356c6b18ae506022bac7118d091b0a212467b8223093a035414c8e69016d00e65718ae7113e32140b682db000a3cb47788c6d0a7a3514068808d0e1a113c6a683b303ea157c6ad8d6315ca0c045758a53002e388c684838f04e23a84707886715c200e412283910c5604c425b802b100a397c18c8315032a0bdc07f823908a600cc05d88ef1c2e38b441f8e691b0a14c4314857509221f445778e7508820ca423a8571028902de5778e750ac23a8422b4039802e3514636808d1a9a14f4068870d0766388c70788671d420b6c778844f03ea157c6ad8d6315ca0c046c288490a4e2bbc49b84f51e0a19042b7400595d23514636808d1a9a356c6b18ae506023614424853d01a21c341d98add15c62b9c575801715c200e43c784b11cbe088c6848cf7093a388c1bb844f03ea157c2938ef115de39d4220856108ea1a2c75080f70bda1f447348e7f0f723be426d86c305b60b840028f051e190016088864d000a16840e3403595ca0b8425a864d048a21d445a862b08460a440e380b70056217c01a814287cb0c7c2c640399a1231b467b849d15ba005c5738ae1030a16247118d45011a353429e80d10e1a0ecc6ad8d6315ca0c046c2884906ee113c0fa855f15d6149c7788ae302da227c64280d505320f5457784410ac2176c75085ed07ca134438f827d1e0a397c16d81cd1cd20afc3e8888b1e4a39d473f87b91df23c34088864d048a29e4304862b084600ac17a803887cb3bc456e8aeb002e2b9c57785611d42388c6a28c6d011a353429e80d10e1a0ecc6ad8d6315ca0c046c2884906ee113c0fa855f0a4e2b8c67b8ae11a12127444f8c8501aa0a641ea84410bb617b449b816d1cea1a2c3e883e507e2193400282d1029e0b840e343f195ce2b8c5758add002e2b847118d4518da02346a68d5b1ac62b941808d85109233dc684849d113e321406a829915de11042b08ea11de214f4068870d07660ddc22781f50abe149c1ea85db0bda39d434587d105b601ec72f8e691cfe1ee477c84db0d8604447828f0c8073217c01c43e59cea162457284f505fa193412284bd0c56108c170842b0056217c01a8314879714e433e82cb10dd0bf67788f0505b601ec4458e5f0afd0a062c48ae5096a13cc11a42758dda1a72127c5871e0a1a120b7c57509221f4457784410bb61ee40b741919df2164a0b7c5ed0fc9048e7788532823f16243d884530c5a15a206fc2ab0501012677d811e802f005c1498ae4802f14b45758ae315ba005c1a581230a5a2bac571801714a62b9c4668ea11c1e388c636853d1a8a0344046870d1a9a2bb47308cf71b0a22c44338add15ca0c046ad8d6310922b84574834b11ee23c40bc8c8504ea0f547348113089e10142af82f705a21e3c44c88a106b6187451c8a350b363cb45778e75058211d406f86f10c560f7c4028048824723dc478817915bd03366368add019a1f3a089cd0918da127457283011ab635140898ae282433c94088411381aa093a00bcae7002e2bb456e8aeb15ca14b4571807511e62bbc575894713b61c944e089c5139a294c4fb80cf146628d4090887f0226133a090c45111321c2c089c2bd0795037e34587d1041e15c42bd8e7f0f72037a00bccf71cea3984636853d1a8a034404680171b0a183c38688b10abe0bdc5718ae70c9a) (ReplayFast.packedGroup 6 0x16ac164861b0b160cc432d8605001a2b941c5807b050e0c8456f40f385aa162c0c282470a9a1fa457283cf06710116022810f15c901de57681570936099409540759a8a31b456e862901e603e40ab87d511a1011672f8aed008e00146a28c6d0a7a03443868d0915c62b745708cf7093a011456f8c830df22b9c6c28aef0e32183c45882bb01aa11042e38e1905ee01dc2ed8075139203ba03acaed15c212d457282e11c322bbc22082db0b56162c72f8ef11d420d8c2f685810376071c7828e750d161f444458f2502223c3477c87b91cfe39a42518e0f0805011602384b5000a16ac6848c6d19ee1274570858b1a8a02346a6853d01a21c342278ae315ca356c1d982e115ce358c0fa804506c616040dd81c71cbe2b941808d4518da02346a68d5b1ac636144248add15da2b8c5708aef0ac2342467b849d13921c940778c8501aa159c734853d01a21c341d9844f03ea171c17b8ef11c4a0ddc232822308820b6c7828e750d1639fc1c0888b1e4a04447868ef9087a204c2b8404595da2b9472f8ef11d4201d42e382f715de110473a85d70bda2b945768ae706c612d42d582e10b1616040dd81c715de39d40838f05088236143918ea1022e0b6c72f8ef1021a217442d81230c3e1a7c29c8ae9092a0d8c573848308e2197c26284630b66011423c880906e5048e57684411cbe351456e8ae91c1e110c70b80dd0d161f444458f2502223c3477c87b91cfe39a441f85af0806018429880d502aa048c642410d95ca36147508ae715ba043464280d51c3201dc34587d105fa128c70784028247235c09383f4822f24dc57741158a620ac473f411393aa2774392826d099e2264290404795ca011c087c2ef15e1042e24d850b0e2214ec33e87a5073a0efc25940f39a8a18a411e823b032a0b140794105851e1ffc27d40479a8a31b40468d4d15ca356c1808d63008e3614424403998da00e456e40f780820e0a078c5db0f7217b40c840bb90ba09aa023cae701762b9407b800515ba011c05d8ae315de03c457440f782322bb2079c7b103fd03c64e4872515ca108c25b860915c206142cd849b0a16073429c853b01e604d424a8ae50c5609142cf843100fa0e6c16f82e701e103ce0778ade81e30e743d2870681772b9c57080bb15da032457440bb800a3514636808d1a9a14f4068870d0766113c0fa85c715ba2bbc02385611c4a0ddc05d844113922b8c6848cf7093a39d43928ae11e5a36140778c8501aa38642b381e30d16048c73f88131cd503be4a389df085a19c442e8500808f2b8c7508d0918da33dc24e8ae11a8a02346a6853d01a21c341d9844f03ea171c57780051cea03bc5748ea115ca046472f8aed088218ac12284b71b0a2b8467b84431e0a383c0c2859b039a171c17b82db15ca3cb47788d451c2e03741a3868b14a61f440fc8e7f1cd220fc201853101aa0c8c11c8c85190613cc057804681df0b6c07780c915d103be73a8f2d1de22bb472f844105ee175c782853f04461a2a075cc6d0e2e2b72066c187034d032630d8640817710a40b584430d9d02de0bc80eb033501d61808d851091011e14f86b50a8900e656f8c830df2079a002c00505262b9201ac47d0dd60752019cc850e560aec64d8c990f621e3408a403188821ee43f24029811a35346b18d851091007624e8cf6802f079c3b5400595ba2bac573800501e603c4571803115ba2bac573800501c6007450082d10f1e2b74575801715ce2b8c0028ae5003a27dc57785611d423bc47118d4518da02346a6853d01a21c341d983011ab6358c1a9889f190a079c4778377089e07d42af8527088239d42eb85ed1a1200cc0b682db1e0a1ac40788d850a622b8467b8e19060e0c6c73583d51cfe0afc1c081f900523cb2018c48915dd007656e8aeb15ce00140718017003a00c416881ab15dd00c600280f301e22b9c5718aeb15ba00d456e878f15d63514636808d1a9a14f4068870d0766388c5718ae7003a383c4338ae50602356c6b18add000a0d4c44f8c8503ce23bc0648e171c5a20fc1ea816d002e2a542ac869b089e07d42af842901de2bbc73a84410ac20f8c23a868b1d423c1412287d10056083c06b80c915ca0c046a28c6d011a35346ad8d6315ba0d4c0f388ef1c2e38b441f8d0900662b8c3588d850a6218a47358e7f0f72232c0188cf6806b122457740319e4a17cc57283011ab635140b98efb071a3c347968f2100ea101c72f82d906ea057200ecadd15d62b9c0028ae301e603c401a8add15d62b9c00280e315c61aac529801715de24dc00e885d10b60b44030887311b22ba408281fd02161c04206827110ca21ac12c401d95ba1e3c5778e7500622bac7118d4518da02346a6853d01a21c341d98ae50602356c6b18add000a0d4c5718ae7113e32140f388ef06ee03247078e171c5a20fc1ea8f2d089e07d42af85271a1200cc358801d002d00d62448aee80632b941808d4518da02346a68d5b1ac62b74002835315c62b9c44f8c8503ce23bc684803302da2b74575801715ce15847508ef10882388c6a28c6d011a353429e80d10e1a0ecc1bb844f03ea157c29385d70bda2b8c00286b1019236142988e191c5a20fc1ea868b0fa22b84014cae5006200d417e401d95de158475084411cea1a2c3e88ef11a8a3614298862905b639ac73f8f0503f1001656e800515be))) (q (ReplayFast.packedGroup 6 0x2de6368c8301d60fa2058cae915da032457040778ce203e421b405d95d2004c0068adf15ce2b840c2859b00ba134406484b7096a2dd425c8aed06b219740a88ae505c606641c580b115de08d4119893707461b1c42d850700c20c6432a8219067101765778add00262b9c5708ae904fa2bb472f800d0b3606146428adf1c1e3bc4636853d1a8a019c068893708820b6c0e685611d4236140f78cf70e1a22c437082f715ca356c180810d05c6021405b8e7501a6385c06e868b0fa201747788e5f18da14f46a2806703de034467b870d11621b8417b8aed0882003473a85d70bda2ba4572810d01a6089456e807703a214c406582fc80bb3cb40788e7f1cd2048c71684031c46221402e849501ed006600c821a825719340eb84228247321441f84a3047a19bc0e8806c808f388c023411f84760b0c1da40d395ca066400880d280db35145728d5b060201b2085c473045e119a081c35f037903de0a3855080db117c442402190b613ba009c01305262b92009caef15ba00345748ae1023e040c0648e5f15d6110c7128c6d0a7a35140688d850116183c2e582f70e1a22c46a6822505b63bc42208ae51ab60c046b188490446176c00984951cea1a2c0f68cf71e0a21c429885671cd239fc1c0888b02423c3477c843d102615c2009c00d15c22b745758ae715d2004c572810d0e320d342cd81850042091c121806d02462bac2dd805b071219740988543034101b657585bb076e0a941958522804300345758ae9069a2b8456e811f15ce004c0818ae5010a127c71280c91cbe3614636853d1a8a0344045870d11620c046a68d5b1ac62124111810d0886183c2e582f70e3208940c285bb05b63bc467b802102da0b8c16e82e510e214c42b38e6900da184430b83bf1e0a0edc152832b00b608140fb813f03ca0544085838680db1c64036838710b6217478280f680432b74778800d15d6389416d811f15d22b840648e5f069a004c6c28c6d0a7a3514068808b0e1a22c4221860f0b960bdc0818ae715ca06641808d4d1ab6358c424801b010a127c67b8021044608940c2812b005a20c4438839f0a6206842b3885b10ba39a478280f682632bac1a685bb075a15dc02d866d0a11042e42d80f682072bac1a6859b030a182425b859f0522142c572810b048a040c00d848d092619f2009cadf06b20054009817715c904ae572819915d60d342dd805d092a0c1433c868705e610cc03e88310462147c312862f015e060c24d8617044d006e00c801b093d049e29a8ae48247091c0f4843700fd04360d98214815b2b94056814282172b940cc85bb0c1212dc122862b02160aac1cf87b28027004c25d810c823f2bb457480c915c1045e57581670285011e111804682231db4575410d836a2164572410b868a14dc0a1408b98da022c67b41059a8a33d410084811091040e15386ca81c316642d740b79a8a321405b40359a8a239c01a40b782d235346b1823f10910036006829315c900ce574834d0c921fac131400d95de2b740198ae70e322b8c0068ae901c22b840648aed113e19c43c7885d00c211445298815048e24dc05b89e515c20324576893715c6294c35a877b0b36061416a83a50be2059440a8ae5096a15f427981e5070a22bc36640b7816e10640718a7109d103e642e841881c300cc0028ae90886383c636853d1a8a019c068808d0e1a10146a6800d15c63bc456e8e250b962b9c6c2889f0e3222c4570886708520b6c0648aed1cbe03fc5728d5b060203846b188490b5e39a4338878f10ba3c1407bcaef1cea110413584750d1639fc750858281c30614574834d0bc217942e886b708a21a9434a82d5063e0c64142827f0672193c1f6826280c72b9c3ad842c80672bbc0318f2d190a2b7c0028ae90886383c636853d1a8a019c068808d0e1a10146a6800d1a122b8c7788add05b62b9c07c849515c233dc064810315da397c22085611d42361445880d500662b943708e190806037417b883f1cd20384782855281c32ba42cd8185069a17842f285d10c92190c28785390a760f2c07b80e104c6042a07cc06315c62b9c00682db1e5a321456f800515d2110c7078c6d0a7a351403380d1011a1c342028d4d1a123bc456e8e250b962b8467b81850b3603240818aed1cbe110417b834d092a1a1c6c288b101aa00cc43388130ace119406e8e6b0aea0afc1c084d301f2112c0ae824f017d03e62f085e50ba203e42a0831481f317642f085e50ba2201401581051406280453c81a880571ed4015803711c1019e068844e80c72bbc002800d0c96191457280671cbe001457484431c1e361456e800d15ce2b941808d4518da02346a68d5b1ac6212470b8c8515be018c49b864b0c8a019c03b81e7110a100c41f853d01a21c34227840511621b84371816b08820b6c3268ef101fe176c73482bf03da3c1473a8e7f0702222c0908f0d1df21ee421e8ea10ae215844094077896a16243d8835308a6047c2b4831f00ed019e25a8ae90b120d3c56f861b063a1cfc1af84730156202c041851102fa0ef446e806680c72ba4002834f0b1212d40068adf15da186c18e873f0a222b940be85390a76192c322835f00c602ac35483ef05be019a07bc46f0fd62024365407b878203da023ce170d1638b43e8883f107603c2006cae3000a011c56e804515c20d7c1b18ae7096a) (q (ReplayFast.packedGroup 6 0x32400689f715be2ba4002871915ca00944a382e10332074c20f859113ca0d5c239810301ce236438086a706f200ec117813f0172105402e81590672031c30982ed0dea170c323829d15562aa40b6815b10021262081c94711e60bfc56e8561001a27dc170819915d2074c0db859106ae11cc0a08691029e13043ae813f043a077c04c8159029101e67508c6d019200141128c8315ba2b7c37c8d8501b2386429e8d4501a2153c3868d4d01d600d4711837715d20a640f18ae50602356c2c78e6b0116019c0fa855f0272021c7078007048e01e2003caf1019200344fb87d1041e31b46a28add15be1be46418d8515de2bac57283010b1e388c78283e3017a2a545448a8f1cc2029c06988cb0092001c07c8aab0bde093207bc28b045103ce2608378801f2b845728ae901ee0b8407980ab001d03ce56f810301922b9c572889f15ba1c6457480f702de114408380f282df2b9c0818add0e3210da007c65f001d05a652586c482cf0e9c0a1400f8156003a081c0c915ce2b745718ae5020e05c40818ae315d2074a081c33915c2021403c8143048e090c2ab80b70205056630f84c900bb026c121805c81932b845788add15ce220c4298aef02ce05640648ae882cf2bb449b86230e3e13ba0accae704222bba0abc97312ea13e2013cf191e361af450c8026814735145718c6d0a7a342c2a78d4d190603ac051415186561c5207bc31101ed05265728947091623d43b841478f72034a0a2cae115c6130c0e98142827700ec3e541399c4615e2098c88308ee1c7434640a195c6342c050412b9cea011a082cae306aa0f1205bc2e30fea12fa054cd0b15c62b7456f86f9016d028e28982250209028611286fe80332b94571819905c609045a7824306d2015c391838b045e1f8c18784c3036e107c00c8143099602bc05080a3015103e657880f9094d048e05380d385b6034a090c0311cc104560c6806c81bf029c08a4079830a021406f8078823f2b9417080ab046208bc19341158116021c3e8820f05b602fa07ccbab094103de1ee836081e30b6c05f40dd847a047a069c7d1019b083c05fc8cb0a3102d678c854b0a2e23d2058c88310c6173425283db0e3a27ec3e1880f0731005e636808d1a9a358c4248e171c5a20fc7348add0f72029c2cb8016814f15d427b408b91d21242043ce7508e901b60bf808680bb208420980b5081d011e1c082690659010e7348e7f09220e041078571087a0332009c82100861eca006c00d05262b92008c249039500365748013001a3bc4636853d1a8a019c0688add1c1e017416d80b11b0a022c0f78d4d0e1a22c43708ae119ee0614112859b0192397c06d82f71d422bbc73a89370882175c2f68ae51ab60c040cc810d1ac6212470b80dd0d161f442698011048e091412186fb1e0a222c792812108723c340ae8ef9017e1ee42c38e7f1e5a39a42d684b5095206dc204864b0c8a029c29c853b076a20fc71684031c4614c43548871062618ea008c01315ba0174058800d15d22b8406d8ea11cea2bbc2208d8518da14f46a280d101161c3445880c91cbe383c57283011a9a356c6b1884901ba1a2c3e88e1700ce07bc37082f7044a33dc573871905b63bc40238f2d0022010431982d50a42227c7828d0b03f2127408a4011808e3cb40088add00260174058800d15d22b8457283011b0a35140458d4d1ab6358c424808501b63a84636853d00ce383c0f780d10e1a22c437080c91cbe0bdc2cd818505b63bc4069806d0db60d3478281430ac618ac1c94047801a2ba41ab81d300d9004656e801300ba02c40068ae915c22b941808d851a8a022c6a68d5b1ac621240868aef088239d406d8ea118da14f40338e0f03de034438688b10dc2032472f82f70b360b6c77886fb00da08ec0e983091e5a06d418980110d72011a036c2db1de2004c56e805d016200345748ae101b63a84636853d1a8a019c7078d8503de0344045870d11621b840648e5f05ee2bbc2208e750bae17b457283011a9a356c6b1884901ba1a2c3e884d30b362b9c38c80d309a213cc782888b1e4a03c4778801315ba0174058800d15d22b8406d8ea11cea2bbc2208d8518da14f46a280d101161c3445880c91cbe383c57283011a9a356c6b1884901ba1a2c3e880d31e0a222c5738a0109a2019c0f786e105ee175c2f6859b030a1c6416d85ad025612a40db8a270242192c32280a71e1a3be43dc8e7f1cd201b431b809905a2146c0ee406d95d22b842cd8185001a2b7406986db09a2383c57283011b0a35140458d4d1ab6358c4248e17010a066467b8c6d084e08c43128c8310e20ed403688e281e33cb42c382d902ba02fc2728a790c6d034e16d8ef100262b7402e80b1001a2ba457080db1d4231b429e8d4500ce383c6c281ef01a2022c38688b10dc2032472f82f715de110473a85d70bda2b941808d4d1ab6358c42480dd0d161f442698e17126e089467b8ae70e321be406982e3190621c42988403094639a473f87b91df2136c07882db1de204ac0908f051e1903c6796807704061472069c68b0fa22b8457280850192397c112818519ee361457382db1de235140788ae115ca02142cd8185096a034c14081cd0e12050c363839e81e33cb403b8d0b093a14c420184a31cd239fc0788609096e13fc1cf871081a72b842cd84b503a613ca065ca490db1) (ReplayFast.packedGroup 6 0xd6400a83af0032149432b401995ca1a1c575835905e6005419c859c800f2b9c007800115e2032400689f715de0d2c30e88f111ee0b4450683e280072b8456e8aef15ce0324006800f00022ba40018aeb15be1c6444f8af113ee10342398ae5086e148412382d506ba0c7430d829a80072b7c44f871915e227dc1a580cf0c3a1ad44f288f111ee28d423f82d1045a0f8a000c003004e000c0648d4515c631b429e8d0b0a9e3534068870d15e2003400789f71e5a019c5738aef1e0a2ba456e8ae119ee08941ac849d006a239c0fa80071c46157c3d4861d1c1e219c5728d5b0602066405580a11cea23bc09c8e17004a3614298829903c6021c0008441126e2a542b0868b0916170c750841700d20aa406981950ac9000657880c9001a003c5738e0f1c2e388c4338ae90532078c0438e7515ca2b844fb8f2d15de3c1456e8e61004639a4750808b1cfe251c39288f913b6011c527820f003215c401d8af10c3a28e451a8ae11e5a097c16080e310fe0004277403b887a03c2013caeb15c20824572402581562b8c2398051044211540c981b50df60c441d54023810e3984734808b1cfe021408080d280032b940cc8af1048e0b4400088d90cae049c05a8023017e016421e401988e618a411e83390b86187c18e810d010a08bc0378194800f2b84001820915c9000e0648d4515c631b429e8d0b0a9e3534068870d001e3cb4033800d15ce2bbc7828af115d22b7456f8c8301d61be400c8aeb1c4627945708cf70392089401a81f50abe04e41bb8ae51ab60c040cc83511c320a640f18087000618747078a351472001c04380c906022bbc56f8aeb13ca388c56e8ae70e321be46418d0b001a35147828af118da05b431b8485026e11446c2885d10b6097c43f858f1cd6022c05b80791d42034c06f87b91cc209442948aa90bdd001e0038af10c3a28e451a8ae115be27944fb894711f223cc17f8a4f03d6271436a803a800f3a846c2858f1cd6022c00380b70fa2034c42e885b041e029c0308e61110e14a40188a4f03d62aa412886d50bdd000e56e8adf0df203246418c6d15d6072429e8d4501a22b8c685854f0e1a019c6a680eb15c2089401a81f50abe04e45778d5b19ee2b941a88e191c460ddc574829903c6021c0cc83011e5a3c14001823b0082383c3148e6b1b0a022c128802515ce2b7456f871915d205b422882d50c6500960358af1019200345738e0f15c62b841128cf715de2b7c4f28add0e321be46418d0b13ee3cb46a28f0518da23e42b081eb1cc2009c1fb8025065a0332035cea10fa2034c1078121014d006656e8adf0df2342c0758c83019235145718c6d0a7a153c6a680d10e1a003c796806715de3c1457484430b762b8467b81c9044a00d40fa85c71b0a0c0c5728d5b1c320c040cc86e302d6071441f81e3010e01ac0ce805500322b8c2dd8ae115ca0664035819d15d20d342398395063a1a9a00cce25080239ac04580b700da3a843e880d3041e029c7308019006101b6571822515ba2b7c37c8c831a1603240068d4515ce2bbc7828af118da01b470780e501d2216c128836b1cc2015a035cc6d0a7a03246a280d115c6342c2a7870d1a9a03ac5708225006a2b7456f86f91906072467b8d8506063864371806703ea171c0b58ae908862bc40078aef15ce2b941808d5b038a20fc0f18087069a1c6479684731e0a05b43c781e908a2217442d82d506ba01ac71284011cea39ac73f808b016e02ec5748ae108e60d3403d40bb80b201b4750814680d703241ae8ae303320c0456e8adf0df2320c578800d13ee3cb46a28aef1e0a31b430e89e500c2383c19b888711b61b7c41489151cd60ce403582cf0116187c14e80b7091501b6571822515ba2b7c37c8c831a1603240068d4515ce2bbc7828af118da383c12880571cc202ec30a4057860604ac10780f1004b39d40fd40199cea39fa007cae908e603240068ae715de2bc456e8357001e2bac002801915ca066457081d30b220b8401282e301560d643f1822f027e27dc52980cf00020c4408d830d0d4e0cbc19c805715d62bc4390883305a20bc41f1878f15122a3c44c881709bd015e02b836d00da1b2428f876080af2b9417080ab027e08bc3f18af1023e0c2c12383e30c3e2a54037402580322bbc573800f15d62bc456e8adf0e32227c4f2818b059a1c1421b845110b61d2c20d40198192003c0028ae906ae00345778af1004a2b940cc82e300ae02ac3f18ae103a6130c1708657045e0c344fb8145015e047c20b82470d360a0c2758018804b0094570407995e2104403c8500816f2bc449b89471cc23a840914079938a00ee57e82bd0f750096577800f15d62b7c4f28add15ce1c6437c8d0b01d6320c0648d45000a31b429e854f1a9a034438685ad1c462ba41ab8067001a2bc4112803503ea157c67b81d3039204e41bb8d8501b2386414c81e3010e2b9418081991ab6163c735808b007621744a7870504ba03e434d802502da0ba405b40259c1e161401680251d42001a01dcadd15be1be40648c8318da0724007800519ee342c57481d300f22bc4064800f000a2b7456f8aef15ce0034575871915ca00944a38199036e279447982ff0076216c0108253039e1d4407b403b95d2164456f800f15d60d5c2398ae70076000418880f30d2100ee56e8aef15ce003c575856115e2)))) (q (q (ReplayFast.packedGroup 6 0xc56e8aed139203bc6428d851ab631b43158245100a005467b849d01aa383c49b8a950fda04a4048807513ee0e5c7968687060235141a684430882397c782802115ba104467b8e2515da2a5449b8d8515ca0c046a284411ab6397c7828c6d11fa23ec0398aab15520bec73a8042804316dc08887b11cea010a00ecea11cea006200bc01702850066576893715ba2a543f68d450882397c7828ae90b5e39a415f87d1041e39fc3dc88cb009a15ec2b888130a621a5c358809102aa143437980f50776121c16340158d0e2b943158245100a167c1a684c70b560784391811110be0acc049855b0ae617fc0a8400380060a4c572400f913221fc228400380022bb45748add0ba224dc2f0800f000227dc5768a9515ca24dc2f185e50c562ba456e834d092a000c44186f710a60534252883302da0fb423588c90669000e572820915ba00043268007000217942e8864d0bc22b94315808900022b943158ae9030a166c00185410055003e00681850b36220c4298a990a12054c36b834d092a0b5a003c9f715da2a5449b8655019e06ac1e48909120223dc51c8a3505a201cc3c78aa911321b7438589cf09c20d0c3b487370e920082001c68707360c6444b40018002001c570400195e20324006800115da2a545778ae7126e2b9456e87ed001e18542948aab1552005454a893713ee122c56f848914a6000c0cc8814802b2b8456e8af115de03240068001001e2b7c576893715ce185442d885d04d63a845778aed0882397c0648c6d0a7a351406884dd19062b740468d4d0766019c0fa863105ee2ba457584431c4a383c43380ff0bb6356c6b18ae506023c146c2884919ee16bc4388e6901aa0afc40987d10aea083c3dc88cb009215ec73a8570801f2b845788aef00022bb449b80c9001a18541238a9515ce2b944fb848b100a217442d8ae9081a14a456e800f0832294c0d580610e4e06c441385a30d66031451c8a35002e00545748591081a2bb449b8add04560d043fb831f0b1a0fb436e87570a41005643981570762163418f87f6801f00040648ae50602356c72f8d4518da003c73485af011a35346b18d851091003e0078af115de2b9c064800d00022bb449b8ae90c2a216c42e8529155200547508e5f1c4a2bac2218c6d0a7a351406884dd00ce383c20285cb05ee3cb42208f051b0a22c443380ff0bb60afc06987b91cea39fa00bcae5015e0aac14f8544802b005456e400f95d21a1c5788aef00022bb449b80c9001a18541238a9515ce2b942948aa910ba216c1808c6d0a7a351406884dd1ab62b743f684411cbe019c2e28d85067205544588325001e07d431880290ace0bdc1118e690bb60afc00a8ea10fa2083c78288130aea1ee446580490af639d42b8401593ee24dc4e484110e4a14040898a3502d1003e68480c91b0a351463685310039001e57380c9001a2bbc578800115da24dc572800704122bac57182e303322a545748add13ee185429481ab0916091c42e885b05a21c9c0308661033a017c02887c701fa00b404e80a5013e179c3fb8b6307c1001e0008e5f15ce03240068aef15e22bb449b8c6d0a7a351406884dd15c6342c2a78d4d0766019c0fa8d5b1ac62b9418080a911de171c17b8add15be06641128a95088227dc30a85290916217442d8aab155209ac750800315d6389411185db1b0a22142b38e69057e1f441078cf715ba2b7c37c8c8301922bbc5768ae50602356c2208e5f1a8a3c1463684010aea1ee446580490af639d42b8400390b6217412389f715be1c6454a81ab13ca018434882d101f61b54114879b0e961d34385815f019628ca000cae100062b9c007800115d22bc4064800d13ee10347968c6d0a7a351403380d115de3c140038aeb1c4a1a1c2218ae51ab6137418080ab1b0a22c40fa86311c1e219c2148017048e00dc00a8d09011a35346b188490b5e385c0f1808700322b9c5788017001e00dc0118ae908e62b9c007800115e2032400689f7081a001c5758aef00062b9400b885b10ba1f9c51583370dbe221c528839715ba10444a38037048e05b444c807d00f2122c544811280471484574847315ce003c0008af1019200344fb840d000e2bac0018ae5002e216c42e87e714560cdc36f82470d0e0b540c2887880333a8400c8441126e2a54294818115562aa44028e750d161f4410780311cfe39ac409802315d612546a28ae918da2b7443f888f19ee127406a8531190a347c26b825b0f3627644e784e107860a9418b812500f9008e3da822b004500660438ae508e63984734808b01a60064402835d0c5e189416582d3077e06e2011c3170285006602c83fe802b2ba43d48014802f2ba40038aeb08860324636853d1a8a03445778ae7001a00040078af113ee000c26e80671b0a22c40fa86311c4a2b946ad8e0f10ce10a41808f2d1e0a2b741f1878f152a227c7308c8501fe021c00b8ae9000e2bac22180c918da14f46a280d115de2b9c0068001001e2bc44fb800309ba019c6c288b103ea18c47128ae51ab6383c433842907c62a5473080ff010e2b743c7889f190a22840b68a8f151202ac18086871e5a3c141cb81cf05f633dc0e882010aa2035407086291cd215d404580191a12015c68e8d1f067e283451740179d4202346a68d63109216bc734808b01a6005c73a8e7e802b2b9457584950332) (q (ReplayFast.packedGroup 6 0x277c4a380190bc22b9c2088ae100222b9c00085d10bc2251c0018adf13be2b941228add0e362b8c0cc8ae9079a1f7c3fe832f069a1174223804315da036c4e4821f003623f447d812705a2094a008caeb11e619a4022843508b219244e089c5002229d44568add00062b7c57580db15da2ba400089470b3e23cc4ef8ae5048a2b8c0cc862b0b0a0a241978a2b066e012414e84ac80332b740018adf128e277c00689f70e362b8c0008ae50c562ba4573841115c2092400c8d5b15ca0c040018c8318da351456e8adf19ee361437c8e0f15c2236c57182251a1603ac01d803911de22141b2853d011a1554386847d0892008422781f50b8e3c145748443003a00bc5728119000100be5768e5f01b611042ba8e2507ae0afc1fb8381087a083c46585f70e1e00fa00ccaeb026a036c479866915da2704239860d078e2714022801110b629d442e801908b61bec04d83e7011e0c7c059843b095e1abc36a84d880330004572824515da18340e0800d13ee2b8c57480190b7a16fc28a8097066e115408a8046803300042668ae5048a2bb430681c115d22b742cf8ae3033218ac0018adf0b0a189c0268ae315ca06d400980190bce01041bd8207005e0b940ce404d8426085c02f84d5074e1d340a186910eb200bc46c870106fd012619c82071129010e572824515c618ac0e08015008629d40da841d0959011e05c8142802327dc00880bd15f90116452813680872b8c31385bb15ca084c125805f02cd005657185bb15ca09140cc862b002a1e3c0da816d0676067402a80ac802b2b8c2dd8ae5048a0054125816d070e13b201dc08d038500c601880250076057201fc02b006200940ec803b804e0b6c790403783e20c0c70c81c4806b01dc57340319e4e15b2016cf250ad900ae77d8f0c8053386437140279e5a1efa012cf2d07f9008e03285da804307cc373401d907e39aa00cc05d15d9005e0778ae6802b063c5714009867a2b9a003c9e90011000e0008ae50c56001c00184b7048a1692008ca8915522a1a003c00715d60044000800315d22b7400a8297029a04240964015800200442ec85e1000e2bac2f2808915ca17440018ae90c8619241a68ae10382047418b839a800f005400380110002178c0018ae915ba2b9c429888308e612541a6883309dd00560038011000217942ec85e10ba2000c5748ae108e60d342cd8ae5011220a436f81c10285001e00880010c9a17942ec85e10ba2000c5748add002e11cc5738883000e294c10683f3145e0d6c19b8019000200442f18add0c9a2b9c574800308e6005c003814d07e6214c3c7871d00c223c439088830bca176454b860b002a1f240b2873b04aa193c01f40198056020a003cae3000200442f28ae503320b8c57485d9018223d427282a7000d005e00880010bca17642f085e30ba2000c574800515ca066457081c1049211cc05583590df6195c40283110b360c2a008c29315c9002e18e859b0d72225a001cae715de2b94000800305c60914272862b0332067c33380c115d2001e15681990c562b841ac859f0492004431a813f0df60c3419c8627008201440038649040e02040a585d30b4e1654295809506f9001e57082450c5617e413382610b3609ea001cae500020914570801900022b94315800715da000c0028017096e08dc1758ae90b362b7457585610dee220c0a9800b06ae1c8c2d9886d0b3e0b8443a86a1063e071c33e885f07da0b2c15982f880172bb40018add000a1bdc5718aeb000e005c0008ae50c5612dc11b8019003a0bac574859b10da0c7c33f83f3041a1e3c27389d111e223dc3b18131001500760878ae48033000c0038ae5000a214c087401795da000c57581ab000a2b740008ae50c56005c00a8001096e005c576800315d606ac0038add000a220c0008ae50c560bac099826f041605940cb881f00e21c9c0a784f1028219d437e4017802e000c0028aeb15c6213c42880610695005e0038ae50002131c5748add00062bac002862b002e2bb426381ab0c56214c1e9861910be053c0d7819702f5005e00b8aed15d606ac00a401784ee04cc42f859105c209cc13c86ef00e100564fb83db06ce1e3a003cae500022b84122800300022b745758aed15c600145b88ae50c562ba400384b70b360a545758aed0c9a1bdc2e88937029a214c106878f07e60614390871d0ec623c4284868d063e19fc4e8800b1532139a005caeb04ca1b744b989750e59001e326888303560d2c47b86190162129419a8ba906cd000e570800115d2000c1ac81748007000400384b70006011424a8ae505262ba42cd834d15da2b7449b8729030a04242d482d70baa19fc284400795da001c24a8ae50002000c315800b154a2b7437b8ae9069a24dc14b872913ee214c08485a90f1e118c2f5816d07da11ac2d8400b821e2b92003cc6d011a342423d800b1a8a35341d981f51ab6358c0008ae50c56091418080031cbe361442485c705ee140c0008ae50c560914402849515d20d34104800315da2b7400a8a530ac2001c26385ab03c20b8442f84c508d21d14186832b06e20ee402f8053002d00566c2800115ca2ba41a6820900062bb42208e5f18da2b7411185db002a3cb467b849d003a1c947508e7500310076636800115ca08245748003002a33dc24e8f2d1b0a0d3400e85af1c4a2b94104800115d2) (ReplayFast.packedGroup 5 0xc56f86f9190602342aa870d1b0a22c40518d5b1a16351401c8ae50602221401481a30b8e18ac0cc819f048a3a8478282a111ea0abc15680dd04ae03fc06b83d719ee00dc707872f11b60afc2ba87d10f72083c46584fd005a00940ae80271e4200ac30086771c4600cc097401395ce2b840088aed0882397c0008ae5048a36140018adf15ba1c6457181990c56004c67b801518da14f456e800315be1be4641808d0aaa1c3445880a31ab6342c6a2803915ca0c04442802915c6089401b81610346171c0118ae900123a847828aeb0886163c3978575057e0e043dc820f119617dc01f857b1cea15c2009cae300022b84124822500222bb42208e5f18da14f456e800315be1be4641808d0aaa1c346c288b10146356c6858d4500722b9418088850052068c2e3862b0332067c12280091d423c1457482a109fe23d419d82af032a095c07f80d707ae004c67b80371c1e1cbc46d82bf0aea1f443dc820f119613f401f86011c460d3403f81050752012a00ac9e50356026431b85c910ba0b4434886af0e9608a2009c59f15c6066457585bb069a01fc24f805507421234249801b06710046572829300062b7c0098aeb15c62b84000801115ca2b74122860d03822b9c38c81990c562ba42f0801502da18dc22885c910ba0b54030835d0cc202940a180410c65005600880010bc2004c5758ae1002a0004572824515c613fc05982490c1a2ba41ef8ae706b61bec04d89f70cd2000c56f804513ca2b940cc800115d22b7430e8661110e28e414481eb065e1b5426c82b8802b2b945718ae10002004432186490c56066412282a100262bac574820708e6187419b83170091004e0008ae5048a183457081c100120044324864315d211cc571800315be2b745738719079a0d34010816d00262ba4004834d15ca000457183cd048a183457081c100221924321847300062b7c56e8ae70e32066431585e10a5e1f7c3fe8015065e29ec53a8019088a00bc4f284ad053a187419b80488033005453d860d07be119c17880428027030c00984450032091422885e705aa1b7c41484ec80332b9424f802f0229004e3068ae5048a18ac00c8013051a023a017c24915ca18ac0cc819f048a127c154854900260efc1e2805b05490086572824515c6066431582a10492067c2dd834d00fe041402d8055009e042c19c848d0742006e0c483488023000408c8ae480132bbc00d801115ba000c56f871b15ce220c4498ae500062b7c0008add001200842b58aec804300241ef8aec8037004456e800305462b7a008cae500220a4a00cc34d007a06d409d401195de00344fb800115ba000c56f871b15c6))) (q (ReplayFast.packedGroup 4 0x1a54007803514f60b54447800b15da004c2c688c902f21a4c3a4875109c500460018adf001200344fb8add15ce1c6401a800915d22b740018adf18da14f437c8c83011a1554386844f1ab6351433d8ae5060211f40fa8f0515d63894318844300223a846c2884915c233dc1bb81d101aa204c39c801d02c60054000811915c900565768e5f088215d401182bf07021ee410788cb0bee00fc2bd8e750ae1004e4c7898b0f021cf2005caeb048a007c005401195d600344fb800915d22b9c2068add00062b7c44f87190666000457282450c562b84009860d078e070400b82b500c60b543a884ab0b6e0d741b788290021004e4a389df0e322bb44e4855d152a143447e88fb01da0b4413a826a8023017c08b400995ca0a4c004800d00062b7c1518adc80132bbc572829315ba002400182a315bd0026572829315c62b84112801115da110472f8c6d0a7a2b740018adf0df2320c04685550e1a361445880a31ab6342c6a2803915ca0c0444280290346171c000824515ce1c640cc862b002633dc01b8161004600540018c8318da342c6ad8add15be1be401b80091d423c145748aeb0886163c73a872f0aea1a2c2b883810f7215ec10788cb005617dc01840138002004c2f080090c922ba4570859f15c608940088aed0882397c636853d15ba) (q (ReplayFast.packedGroup 2 0x19340018001000e2b9431582b680072b8400080070c9a131c5728ae9037e00145748007000206fc571800315be04f456e4005800a16e442f8422800f2bbc5728293000e00240018adf15ba1084573400795ca0a4c006800915ca000c56f800115d22b744fb800700221744573889f0e322b84206843708a2) (ReplayFast.packedGroup 0 0x1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000040140000000000000000a0084000000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000040140000000000000000a0084000000420000010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000040140000000000000000a0084000000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 86, 91, 101, 103, 170, 172, 182, 204, 230, 235, 250] 0x4000840000010000040140000000000000000a0084000000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
