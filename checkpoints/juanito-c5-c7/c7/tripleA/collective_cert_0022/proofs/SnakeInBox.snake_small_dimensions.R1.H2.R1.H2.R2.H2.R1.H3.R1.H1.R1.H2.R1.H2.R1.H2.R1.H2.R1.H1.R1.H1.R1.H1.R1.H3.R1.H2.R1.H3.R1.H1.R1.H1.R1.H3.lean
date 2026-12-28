import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19a2744688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdedb636a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x119882)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10be10266)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x7f07e)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x153876))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf55e3258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x126e46274)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe9dcc252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbbd70238)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ea1e43a855) (leaf 0x11762726c)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xa213424845)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xffdf825e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xd45a1340)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13165b4b4)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 26 2 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 3 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 58 [60, 42, 122] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10ea1b)) (.fork (leaf 0x15e23c4380f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb65652c8)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b62744d81b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfa5ed25c)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12ce52278)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf05d9256)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11e80c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x101177) (leaf 0x11f637270)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15229444885)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x106e06262)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12589a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x13866927e)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15a2344280d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11a804)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10de14426)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2a04c02803)) (.fork (leaf 0x13e2744d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf7de83ce)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xcbd90240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x129e4c276)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16a2744a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xecdd23a2)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11d88a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11b62f26e)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae34c2b853)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x103e00260)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x124818)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x1346614c0)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 17 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c7250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb8d6a2d2)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11462126a)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd259d244)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x12f65727a)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x60040)) (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12c828)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc458123c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x122e3e272)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x13ee764ea)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 2 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a27446885) (leaf 0x144858))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb1d5c2b6)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ce12422)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf6de625a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x128e4a276)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13a2644a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12a824)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13783e)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xa213c2684b)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x101dfc260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xd5da4246)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13365f4bc)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb7567236)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15e23c1780f)) (.fork (leaf 0x10d19b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfbdf025c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd0d9a244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x12de54278)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x4e01c)) (.fork (leaf 0x1ae2644b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf15db256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xc2d7e23c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x139842)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1b23244c889)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a264)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xdbdb024a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15226444885) (leaf 0x13ae6e280)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x10e18d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xb45612c0)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10f617268)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3a05406805)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xf8dea3d2)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcd593242)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c8c8)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeedd63aa)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x1660dc19813) (leaf 0xbfd7823a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11de34270)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce38c33863)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x105603262)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x13f8ce)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 89] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x129822)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11c808)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11562326a)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15a2ac1682b)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xfddf425e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x123816)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1306594b0)) (leaf 0x400788ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x6604c)) (.fork (leaf 0x1b22844c895) (leaf 0x152874))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc6585308)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a42c839) (leaf 0x124e42274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e23b4688cd)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10ae0e264)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x141e7c284)) (leaf 0x1181f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [52, 44, 28] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10c611420)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12d82a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13b8c6)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xeadce252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbc571238)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11862926c)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xc216428849)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1308b0)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xd4da2342)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e8cc)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x110a1f)) (.fork (leaf 0x1a22444788d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1288a0)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11b806)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13583a)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12223c0880f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfadee3da)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x122894)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x10317b) (leaf 0x12d653278)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x42004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf0dda256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xc1d7c23c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x15a29446885)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x132834)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1408d0)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 5 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15a2744680d) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12789e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xb3d60234)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615428)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x9211404805)) (.fork (leaf 0x1762744d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf85e93d0)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x121892)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d498)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x13e2644b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xeddd4254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbed7623a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11c63126e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f23643c859)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1318b2)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x134e624c2)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a626c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe7dc8250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb9d6c2d6)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x114e2226a)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d895) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12f82e)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd2d9e244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x12fe584ae)) (leaf 0x1101ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc3)) (.fork (leaf 0x1b22844c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13a844)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1a2334648c5)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10a60d264)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdd5b324a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x142854)) (leaf 0x3ec3f87b8f21cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 2 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 36 4 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x13a2344280d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe05b9370)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb2d5e2ba)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424)) (leaf 0x1fa3746d85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17627c4e89b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf75e73cc)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcad8e240)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12964b276)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x13225442815) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xec5d1254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11a62d26e)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc21742884d)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x102dfe260)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xd65a5246)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x133e604be)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1a626c4a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb8569236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x113e2026a)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3a06c0a813)) (.fork (leaf 0x1422744d88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xfc5f125c)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd1d9c244)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13d84a)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x5b036)) (.fork (leaf 0x117197) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf1ddc3b6)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc3d8023c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x121e3c272)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1422744c895)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10960b264)) (leaf 0x1111d9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xdc5b124a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x13be704de)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x12223c4580f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xb55632c4)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619268)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x9a11406805)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12e82c)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xce595242)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xc0d7a2f2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11ee36270)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf21d434865)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x105e04262)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x13766727e)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 1 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe8dca252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbad6e238)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13683c)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf21d41c835)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xfedf625e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xd3da0246)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x130e5a4b2)) (leaf 0x400788ee1d834058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xf3)) (.fork (leaf 0x1b22844c889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x125e44274)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f23dc6c8d7)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x133836)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xde5b524c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x142e7e284)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 3 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 36 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [107, 108, 123, 124] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xb0559232)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10c611266)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b846)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x13a2644a885) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea5cd252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x117e2826c)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19231c24847)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1005f925e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xd4da2246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x13e84c)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x10f1fb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x128820)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xb6d662ca)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x111e1c268)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xda1341680d)) (.fork (leaf 0x17626c4981b) (leaf 0x158880))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfadee25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x122814)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x102a03) (leaf 0x12ce524a2)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ae2644b887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf05d93b0)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11e88c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11f63746c)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13a25446885)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x107607262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xdadae24a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15226444887) (leaf 0x140850)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12781e)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11a884)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10e615266)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10a20c02803)) (.fork (leaf 0x13a26c4988b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf85e925a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x121812)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x129e4c496)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xed5d3254)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe57523a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11be3026e)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1b634c2d853)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x131832)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd75a7248)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x14a23442805) (leaf 0x134e6227c)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 66 [70, 82, 2] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c738c)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb956b2d4)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x114621440)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfcdf23e2)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd259d338)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x12fe5827a)) (leaf 0x3dc3f8778ea1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x43)) (.fork (leaf 0x1422644b889) (leaf 0x151872))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf35df258)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12363f272)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe3dc5f8b7)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x109e0c416)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdcdb2362)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f6774ec)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 2 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 36 4 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 32 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19a27446885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb255d2b8)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x10d613266)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13e2744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xca58d240)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x128e4a492)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2644a885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12a8a4)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbd5732e4)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1378be)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x19a32c2684b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x133e6027c)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1a625c4a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe5dc4386)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb7d68236)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x11361f43c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19e23c2780f)) (.fork (leaf 0x1422744d895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfbdf03de)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd159b244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x12de544a6)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x5602c)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf15db3b4)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc357f2fc)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x12163b272)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ba3344e88d)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xda19431825) (leaf 0x108e0a412)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19226444885) (leaf 0x13b66f280)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 25 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x11718d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb4d622c2)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10fe18268)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5a09406805)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf95eb3d4)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcdd94242)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x1e23b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225c49817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12b826)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xc057923a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11e635270)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d638c35863)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x105603404)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x136e6627e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 20 7 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1298a2)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11c888)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x115623444)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7e0ec1b833)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x130e5a27a)) (leaf 0x400788ee1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x73)) (.fork (leaf 0x1b22644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf45e13c0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc6d8630a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x125643274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fa3b46e8cd)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ae0e41a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12689c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x14267d284)) (leaf 0x1f23dc6c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 36 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x19a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb155b2b4)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ce12266)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3605009912c25044018) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d8aa)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc958b240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x128649276)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xeb5cf252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xf21a42c849)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1015fb260)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xd55a3344)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13365f27c)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1181fb)) (.fork (leaf 0x14224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe55c3250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x11b886)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1358ba)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfb5ef25c)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0599244)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d6534a4)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x4c018)) (.fork (leaf 0x16e2644b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf0dda3b2)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc257d23c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x11fe3846e)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x16a2944a885)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xd219431845) (leaf 0x108609264)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xdb5af35c)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x15222443809) (leaf 0x13a66d280)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [67, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb4561234)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1348b8)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11221404805)) (.fork (leaf 0x13a26c4981b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xccd92242)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13c848)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c49887) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee5d5254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1388c0)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca38c32863)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x104e02262)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13f84e)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 8 2 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe7dc838e)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba56d2d8)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x114e22442)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c628c31823)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12f8ae)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13065927a)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x64048)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf3de03be)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc5d84306)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x13a8c4)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1c2364688c9)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10a60d418)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1428d4)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 2 7 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 6 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x19a2b446885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb355f2bc)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14266)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1201c02803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf7de825a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xcb58f240)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12964b494)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11d80a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11ae2e26e)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1aa34c2a853)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x1035ff260)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd65a5348)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13466127c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1a626c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb85692d0)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x113e2043e)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ba2844e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0x10215d) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13d8ca)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x5d03a)) (.fork (leaf 0x1422644b895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf25dd3b8)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x12263d272)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c236450899)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b414)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b1360)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x15226448889) (leaf 0x13e6754e8)) (leaf 0x1fe3dc73877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [127, 115, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x11e22c4380f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb5d642c6)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11e21c07807)) (.fork (leaf 0x1762744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12e8ac)) (leaf 0x1121d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xced96242)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12c6514a0)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xefdd8256)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc157b2f4)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x11ee3646a)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3ec3e87b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605262)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12581a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x137e6827e)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 31 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe95cb252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbb56f238)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c)) (leaf 0x1c237c6c861)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf21dc1c837)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xff5f725e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xd45a1246)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13165b27a)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf4de23c2)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x126645274)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x119802)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1338b6)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x143856)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 3 2 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27844ec89c71cc625a44bd898b133626ac4d189a5015212ac4344e6393c2277c5128a2312c2258c05584ad10d1399e65f8e67144132fe5098e311429399e7338e611cca283c50889f913f632fc4d689cb1cb627c472fc9df1166278272dc9d113b532fe4fd89f9134622c44d24e659cc239944d94e619cc233044ce4e619cc238bc4c64e619cba39844be4e679cb2399a72ece591cba25aa72cce591c5a255a72cce591cae39544a08943127224ec49589171222225c4894e679cce39747308e65198238bc4fb89d113b627d44f089df12d625f44c6899d1366272c4d689af134626944cd898b12f625a44b08963015a12cc4344e659cca33044cf4e659cca38bc4c74e659cc239944bf4e619cba39844b74e5d9cba38b44ac4e5d9cb239744a34e599cae39644964e57924a38ac4934e679cce27444ee4e679cce39847328cc11c5e38b472c89cd139e26e44dd8e5712b225bc4bf898f133e26c44d989a5133a26344be896b12ae32fc4968941127611c44334cbf924a32fc4934e579cba39644a28947127624b46b889269ccf399c6608e2f1cca39847168e5d1cb239544da89b71346267c4c7897f12da25bc4b08959128a251c49c892f003e244448b4e619c5a39844ad4e2d929e38b44a84e679982399c4d04cc1932638dc4ca4e679c5e399c4c84e2f930638bc4c24e679cca399c4c04e659cca39844b8897312c2256c4a78cc112a1399e7338e6512e9399e7338e5712bd399e7338e5b1299399e7338e5f126d399e7338e631245399e6598cb1121d399672b8e6112b9395e72d8e571295396e72f8e5b1269397e7318e5f1241398e6588caf1219398672b8e5d1291395e72d8e571265396e72f8e5b123d397e6578cad1215397672b8e591261395e72d8e571239396e6568cab1211396672b8e551235395e6558ca9120d39566548ca7120939467288c769ca731d4728c87b18e5391e7238b729c9f391c5b84e4d9c8e2dba725ce4716d939265b58e4790e62da2722c00911b6002a721c00911b2002a720c00911ae002a71fc00511a6001a71ec00511a2001a71dc005119e001a71cc009116e002a71bc005115e001a71ac0011156000a719c0011152000a718c001114e000a717c001114a000a716c0011142000a715c001113e000a714c87d10ea2232713c87b10e6222a712c87510fa2222711c87310f6221a710c7830015387e3c0800a9c3b1dfc0054e1b8efa002a70cc77b0015385e3bc800a9c2b1ddc0054e138eea002a708c7710015383e3b7800a9c1b1db40054e0b8ed6002a704c7690015381e3b3800a9c0b1d8c0054e038ec2002a700c75f001537fe3ae800a9bfb002c3ad80089bf7002c3ac80089bf3002c3ab80089bef002c3aa80089beb1bfc0034df38dfa001a6f8c6fb000d37be37c80069bdb1bdc0034deb8dea001a6f4c6f3000d379e37880069bcb1b240034de38d8e001a6f0c6c5000d377e36180069bbb1b040034ddb8d7e001a6ecc6bd000d375e35c80069bab1adc0034dd38d6a001a6e8c6b3000d373e35880069b9b1abc0034dcb800e1ab40024dc9800e1aac0024dc7800e1aa40024dc5800e1a9c0024dc3800e1a940024dc1800e1a8c0024dbf8d02000a6dec67f000536ee2c080029b7315fc0014db78afa000a6dac57b000536ce281800a9b6314040054daf89fe002a6d6c4fd001536ae27d800a9b5313e40054da789ee002a6d2c4db0005368e26c80029b43135c0014d9f89aa000a6cec439000d366e21b80069b3310d40034d978866001a6cac431000d364e21780069b2310b40034d8f8856001a6c6c4290005362e21380029b1310940014d878006108c0004d85800610840004d838006107c0004d81800610740004d7f87fa000a6bec3fb000535ee1fc80029af30fdc0014d7787c2000a6bac3df000535ce1ee80029ae30f6c0014d6f863600226b6c319001135ae18b80089ad30c540044d67862600226b2c3110011358e18780089ac30c340044d5f861600226aec3090011356e18180089ab30c040044d5785fe00226aac2fd0011354e17d80089aa30be40044d4f85ee00226a6c2f50011352e17980089a930bbc0044d4785da00226a2c2eb0011350e17480089a830b9c0044d3f85ca002269ec00905c6002a69dc00905c2002a69cc00905be002a69bc00905ba002a69ac281000934ce13f80049a6309f40024d2f84f60012696c279000934ae13b80049a5309d40024d2784e60012692c2710009348e13780049a4309540024d1f84a6001268ec2510009346e12780049a3309340024d178496001268ac2490009344e12380049a2309140024d0f84820012686c23f0009342e11e80049a13001411d80069a0f001411c80069a0b001411b80069a0708940004d018446000267fc221000133f610f800099f704f40004cf98276000267bc0e3001133d6070800899e7037c0044cf181ba0022677c0db001133b606c800899d7035c0044ce9818e0002673c0c500013396061800099c703040004ce1817e000266fc07b0009337603c800499b701dc0024cd980ea001266bc07300093356038800499a701bc0024cd180da0012667c06b000933360348000999700040338002999301240004cc7808e0002662c0450001330e0218000998301040004cbf8072000265ec037000132ee01a8000997300cc0004cb78062) (ReplayFast.packedGroup 6 0x6cc0d48fad1fc7160c4374fe188a216ba7efc86b0f3215ba79ec86d1e7a176a7eec87f0f961ffa7edc4510a2e16e27ecc58f0b063ea27ebc17f10d93f5629685489fa7219444e8fd1805221927b6c7211ed93f3e434871509de131a7e3cfc718053f167e28c4a9f9b3f1c6024fcb9f8e301a7e4cfc518993f1e5ff8e3d18013f166238e4318913f0e43681ad02fd3f067d58e250b0e16e27b0c5571ec13ed643681ad1f693c76437810f063e0e5c78e81c103353efe0d6886d035a06a40d9886f1f7b160c2ec4f819f02305a7ddcf8118313ee67c08c1a9f6f309c15f8c289f6b0d340bf4fb38522090a6ebc869098e132c6eb8d911c493e6679987e11f3222027d8ce4105e13ebe34587930f713eb62fe886e9f5711042298e249f53061c4364fa79c760cd41214fa590d615bc2bb8e171ec13e8e34c86931f43080c43b4f999c7a3e627cfc49f014e21ba7cecd2f05a93e6e43884e90c693e6615a82569f2f080443b4f95894612947124f9383fe21da7c8c6050c753a26744887e9f1f15cc4354f8d8a6a03ec4364f8b828621c47c4c4e90c693e1e087832102613e16720832705e13e0e381870f1c493e066098e3f18293dfe1f485090a953df627986349ef7157c7874f79860e0bc27bbc1ad03b135961e38d6507953dd60a2816e9ee7201443f4f718a32141c7b7c7bb0f72381c7098e289edb1e7c41d4f6b8e5a38927b4c7090e3a38927b3c7cb0b693d966f284651bc221b40d68f6390ba22027b0c5511c513d7e2c1886f03523a7a7aec5830b6d3d6e738844b088a3d6605a8f5780b2219279cc0530096220a7a9ce410f223d4a782c88110b237bc42f4f49835206940d58f491e0935566aa8e269e9322043e5886d0fc220247a480cd01aa21a443384451e822034385885d1be213327a4c88110da1f843e58807101223547a48f391eae3d044334f57910220347ab885d0e6a0b4a7abc881101a217439a8de705ae2114466879d10f13d5614c829510753ce63668f389ea7191c3b24f5185a60b4468d8d231c453d2643685871e921762782c1ab034a06a4440886d0fc23c147a88e2910161e8442f4f5191021ea47a84f3991021b5479c4f5190da22043f087cb1012216442f8def1e82219a7a7c0cf09da21a27a6c2d7119a0b4a7a5c29b05ad3d2622c88669b1f363c7124f4790da176c2ea85871e8b37847124f438e4e38927a0c86d0db61b4c79fce250b0e11642ec4f3d9e0a3cee2998e289e733894393880d10b93cde0d281b71d553cd61ec88649e671fa43f1886d06ba2202798c6930f713cbe1f885449e5b0b44795c29b052a21a420988789e5314842858e289e4f1f2c4214f25866e0d0c4214f238a2614147144f2190d603cc0974f1f872620744404f1d90d604dc78dc109021e389a78cc86f102e12942fe4f1790d21c6438980b71e2b018c43c4f1390ce116421f84849e230f344404f0f8ac6042c7148e431c4d3c36132825b1c453c2e3d487c09e13112c23f4f0787962202782c86d0a5216142ed4f0386561e6c4354f018a2e3bfe22585ae9dfb21c475686349df703340688ef98c6a21c277bc80510fd3bd610288769de7329465a4e6f9cde2f82778ce6f17bd3bbe7378bdc9ddb39bc5ed4e5b9cb62b0a775ce5b15813ba672d8abe9dcf396c55e4ee59cb62aea771ce5b1571399e7338a589cc7398c5224ee19cc6290a76fce6314813b767318a3e9db7398c51e4cbf997e287a76cccbf14393b5e65f8a1a9dab32fc50c4ed3997e285a732ce6514193b467328a0a9cc339844f74ecf9cc227b272ece5d13893b3672e89c29ce739cc4d44ecb9ce6269a660ccc113313b2666089969c5f38bc4c44ec79c5e261a72cce5912f139b673689669d8b39b44b24e2d9c5a2552761ce2d12a5395e72b892a9d83395c4944e559caa246275fce55122d3af665389029d7721f440f4eb990fa1fd275bc8750ca13ad643e85969d6721ec1d04eb190f60d7a757c865004a223c0134ead89ea219a755c63b10e13aa62e281849d4f0fa41f98ea5805e2192751c5831d3a3a861a6886c9d3f21bc1c8810902b6067a74ec5830b1e3a6e0c2886c9d33143c2d74e97835a06a4436886f0b0616d274ac0cd10ce21a41f8844508fd3a366dc87c10f1e1e1c7464e93834a0612748c87f1d1f1f2c4034e8d8a4e14bc7144e8b90fe3a263e587fe9d0f21fc3f088009d0b07544384d1185a2344416a4e8390de127440b85f89d0314ac29c8e289cff21dc0ef822d03f539f643b868d0d3221e40ef81fa9cf70644433887f0dc21ffa73cc717107539de34687990f7139d6407883e9cdf2f5c71a8bd89cb72ad47198ab69ccb39844f98e651cb5398672e8e611cdd39967308e65139539767398e5d1355398672e8e61135d39ce4d189a51ce339c4434844910cd39c60438865089a219a737c9c713a2276272ece5d1982266a72ece5d1c5e262a72ece591cba25ea72cce6d1cb225a2736c96112c639a67348869081a1054432806110d539a602e806510ca10444354e679cc6399c5234e63947238e451d4e679cce39947308a35144a274473189db1392272c4dd89ad134a11bc4334e63997e399c72c8e5d1c5e39846608a3513a228dc50f8e6b141627c4731896912f639a44c5899b135d39ae5128a2313f222d44fd4e699cb239747178cc1144a288c4f889f313be)) (q (ReplayFast.packedGroup 6 0x388a7ccc811073e2202699cd4710ca0d5482d834d06a622047fd87bb0f8234cc47c815910f2017c19681311ada204447c8879065a219402f905711023fec6a3885f0c263e6443b81df20c2084c4208725055621a2830c86500be077c09890611c4e0ccc7bc4d078b5e145c28c85b51b56073468390591a8e40b41aa834d1a662202827c80b1a531e1c4214d339ff621943dd87c111f221e402f832d1ea2417c7114d4790fe3ccc403502d8b6a21b40e1902d1a0e41642d785170a32146c6d58d4711021fcc7fd86130c7a217c699880b110134ce4368f3b0a8e175423988669a8f160c43781c30b12067c0878121023e042443281cd06960d247138d4707863fec309863d1a660cec1b28e231a52026c43484ef05ad34ce1a581cd039240cc178836d06d234ca6a3c1c30b061624437819f0212043c1a48e270696048408f8865039a07246a390331ef20bc443b83691f5e413c1b68d331fce0f22827c87910ca34bc711828f204e1a543dc8867209e0fc42a3503383ca07ac43b8faf10f134ce1bf83070f7621dc349868b0d2a21e47a882d1051e388a6a3c34b06760d946a38e231a5e34cc69483c91fce40cc3c9906d842a21e2819d0331ea21ef2835d04d112a3a9282ccd070b5e146428d85b51b56070c0e681c920b23fec440906910da40b42c1858910de02540cf8869023e41542a385bd0c7a13a44335069a0b6419e1a69064a0b316bc28b88650a32146c2da8dab0f761f0447c887900be4164436815920b641941a6886d20b623e443c886500be3e6443b81df209a4004814506190ca33bc67a8fa9199e009a832c80710fd416e799835710fd41364328cd119b6009a7ccc88110da23e443c886500be3e647d48d590f0e38a43f785390a8e19543b94f9999aa333c66b808f1d4a219c1fa8f990911341e2d7851710ca1464287851b0b6a36ac0e181cd0392412468387bb0f8223e443c805f065a417c826905920b6411c81881df19aa335c43b8ea510ce0fd47ce8f9989d240fe05d8868a09b23e443c805f065a3d448268e229ea321e482b8283042e406469588770d260b52826c8f910f2017c196813120ae22048268d11052a0a644208787101e38a44378e43207a04247c3825b1c4e0b4c7a89039056e345c823903f1f322162826c8f910f2415c196805f0d2621dc82681df042608646b7906520c21e1c81e8e28a0cb1a5c34382a9054e21a427784c70c7a133430986170c3240fc6bc886d1a3e22140498fa307ce418e2448866a0c321dc82687870e3238a44208e43101e21bc0848e2720721f7440486e110cd417e47c887920ae219414790269a0f07240e18143028207346834d0f87e2219a7cec8670a8e1224829c5c110da023c8234d078b6a16bc6d5851b0a1e146428b88651a0e41243dd87c111f221e402f832d20ae414c7ce869310ee077c10982191a4a416c7118e3b0546343c150829f004a21a4420803f09de219c23f8489099a1b3c6cb905d9bea389282dc5af0a2e21942da9059208e40c466b80269f3b16bc28b886500be143c28d832d026214642da8dab05a60b4415c82b1057a0a3c71187871c52390c82c904720623e7466b81eb004d41662d78519205a413c82a85469f3b21b48238159011a06144418cef0226389a829c8f910f2415c2d7851710ca017c287851b065a04c428c85b51b56414c43690471f3a342c7118ccf011e335c752802710ce077c1f988770dce120a7cec8f910f2415c19687871c52390c1418f9ca0af1a5411788769f3b21e402f8213042e07ac0ef8d6f10ee389c81b903aa0a723e443c85af0a2e219428c902d209e151c829823320aa342c71182831f39342e6859026a0ab334466d8ea710cd414e43c88650d321a4c43b81df007e084c01290519a1e34a46688e22a09f1e1c79d504790da41042c7815710dd40ee43f86e52015341e6838d092076411c786825d2095413612f826120971ffc43f5047a092411c3dd50499ff63f9c788504790ce410c34686990d2613cc43c88770c7a017c0ef903f1e0e3c4468182c31a2e3f9c7d187c100760cb4441813119920862821c2b505a6410c822c69110f1410e11982d2a083060c436503f8c26182c436886f02ae060a81dcd1b1a2a347c1e583cf1ff61eec3e087870f2e38a481e879310f2017c0988d69207540f643f87dd1d1d40ee72190371c4e07ac81c87dd101240ec43b822f060e3bd281dc6dd0d2a0b4a81cc38511ba0e0281bccef02123a8c4375035870221fa819c7bd0d221a34169503190da334c6678182a05f143c2b7502d8b6a40ae2c1858920530674437502790f207a410950259cd2016c7ef8878a0471a3443c502181d603bc432901f87d2151280ec61310bd406e19c87d310fd406643c822d202f077c109501599de389a809c879042a233410c5011910206b41a68f06a01f21a426688e309954036435812f027233bc6b18e26a0171ffc43f5009816a21a2803c86d0b06187c2ed500588f6219a801c1ad034a06bc440886f101e217a747ce8f10fd4006440880f0c16217a7ffc1fb10ed3ff643484cd11d613427fdc7a90f4238a27fcc337067216ba7fbc18110d93fd6246849911093fce0d481d69fe321a47d58e25092a133279dc5291e753fbe1ff840511093fb643584130f3e15ba7f5c63510e13fa60d481d49fcf1eb43d38e289fcb) (ReplayFast.packedGroup 6 0x38b604f8e229cdb211441d8811077132fe4e889d69ccf399c731ce63197e39747398cc11c5e39647368e2d1cae24fc49d893907e6219a65fccbf1cc227444eb4cbf997e28cc76c8a311cd6281a72bce571caa3af448088ff1d7e24444498912997f32fc7328ecf13c2277c76889f9116627ea897d12f10de44c44388b4b03562d22897d12f11022d2c3118b48a2632d2c83c8b48a25f2d2c83a8b48a25b2fd471d8bf6a25744ac4348c1f053a3072895cc1f0e4a3072894cc3f1c823102893cc551c8a315a891cc911926448c892c81910dd448e6498f991921448663c87d918f543ae6408c8321d643d682d8880a1d743ac87a887ea23f0a6c14e883ea23b145c2a2511b90d202dc05a88ad1a1b0b4416a8d111a1a44666978e22a22f00ac44c8028a22b3ccc3f08f06a2272dd43208b76a223004c0068882a21f143c2a2510d81d604c2885c87101aa074a884c43f0b69441e1c488bf06fd44162ec886ca20742b44334f9190e222fc7c8886ca20340bc43550ff8a1e15ba87ec1d310e143ee71f8e24a1f3378c71250f78b12055c43650f599020d3c64150f3895a12bc84f50f1993e3282877ce171c3a41143de4fe59fca21b2876c0d509e221c2875cc811e66320a874c87109d2219a873c721107d43960cf886ea1c7120c43350e183ee220a7acc5b50b6e39c44738f58a08b08cc82250df864a389a86ed0bd04d6412a86dc9b908ce26ea86cc139114604da86bc08b0485435652d853514b9434e2988884a12321ac8488136a16f018c85b50d1913202da867c8790cf223d433b50cd850e0a4c71150cb910a14c41f1854aa1930f5443250c79102416c85f50c584d221fa861c1fd112a3bd2860ce2d1cd942a64348059215142fe42f8880a17b09a416850bb96ea19245bb50b997062e140f981f9110542de43c8e6900b219ec31f8864a16b42c414282912112388c859c25905a542c616a82d104c6422268acd15208142be03f8089211142b622c84651c4942ae02d90a981064022853c25904c6420a852c8611101428e2b1811110dd4286440885b11e6218284fc67910f142760d481ab2137216c4405099a012020c43250738902219a83cd07920e5425e2748868a12b0d0c19b8840a12721e410b889d04394246435889b0265423e305861310de0514436508d8f963a62845c08b0102422615882b51c45421e2ed886c9fc3145c7f0508587e21512756cead053602e2841c0950136388a840c86f033633740cf507f8ae615bc70e8f28a0fb05140ab85b8a0f719943348884a0f306dc306886ea0ef13a414d9008a0eb06cc0dc887120e71854436503b80c602d2838c80f1e4d41be43881ad03a13e7636886d91c493f4637386e3070134c63ca883a9d670a0c15882d8a0a7028c7cf8e22a063182c31c505ba0b61fcc4364d6d90da055c0c24d0f8d1a1a64699c21310f1341e0e181cd039205040a185b50b5e36ac28d85170a1e14644328d071a66343c4408ffb10221f043dd88f910f2017c1969057026235b481888790f0e38a47218e2703d6414c109503199de042474e886ea0a70ec414c88409a1f2194687858310de3e641c888431a521e5c3c98f3b108221e42a3805f0532414a78bc7171e2d414e80c887707e2219a65cc86519d2220c01e8cb90055343e4328d33208e343c82988431a5221043cb87931c5221e4721805f026235b4818886f1d3a32f429c8cef0202389c08181eb003a0e947598d271a620852818cd6d10f2017c4368157073a065c084810d030a389c65e81eb206221a43928213042a415c46487bb11063fec7f38ce9078d40c643c886d055602f41098215206202144648e230122220a829c819073e21ba687cd33208e21941c68393071e0e444378e9d0b1a32f4687905320ca1ffc7b78fd10c661d2c7ce886909d2219a7ced0651ede21bc02c829b1f3a1f047fd8fe71c0e0f1c71482bd0572387444185fb013212c405b4fd18ffe419447e886f0c7a17847e8906f20e240ec1358876a0e30a6c1689059046a21da837c6e110cd3e7647c832b10f24064119887720760b42816c0ff1c4d3f4643484cd1b9a1c2c71250539d3a411c436886520a6219c7e8902d1c46333c66b90370c7a3e742f08ea71cd201647a5c4d110d140b643380931a3640b427484f31e9621a2816c8670c7a121430586e1078e410c7f387ba9fa3219c4328335071635447e8808510d213a431e90590bc221dc7fe84d1060e21e47348e27065233bc0984fd19aa2219c432903720b221dc1838fd11c4e0fcc7c68546a0b3219c1f886e308fd3f466a8886503c60c1c7e8901d99e2389a81bc4e910d2016414d80b4a0a723544338f0d199e335c0478483090a3a9c274805910d1343e1c8886f1d3a0e3c1c6886d10fe343c43b886707e2151c07d80ff1c4e40e4373848320a63c32687d047072221bc74e8cbd1a1e21b27e7c33303ca3de2781cf030652408e81187b89a1f21fc1c68d0f04d240e41c28e27074e0ea467781311cd2013402c805f10f23f3c16882d704560af44414d0f90fe03fc6a88547070209a468788769fc73f8c4364d339a6621b42c1886f1f3240dc44087f31ff6407281bc58310de3e646a3886506960d241ce83910736210c69487970f263cec43c854700be04c481b8e272066418443b83f110cd4186432803f1ef20094015833b1122))) (q (q (ReplayFast.packedGroup 6 0x1e5c3c98f15025d467e841819ca33b1e543dc519b8a2e143c432886b00b23c828ccc8811bb2377442e5197870a21fa8b5c5471b4e15128c9c6e710cd45263ca87b8a307460c43491490762219c37086e9019a0b4411a822d10f21e4c3dc50ed8fc241928cac2350f7142664348e69081e42628c1d1490f96460c1359149075e237c1d891951e1e21e411682d121da033443386db0da611147b3919310d645347f08864a3271e548a188451e961c2c6a45195a30609ac8a483af0756237c1d88f0f10f208b416882d921da033443386db0da61b8c8ca8d2d10de39b44338879045a464c8a6886508860fa4807848922d620e43858e691c4a084c71b8d951b2e07840ed85f907ae42246d4851d11023fec3e051958762237c7878879045a219c16880cd21da0b641d783ab073246544358795228645ac2d48ed0a32b4534432911d87d244728c9c86b0f2a450c2878ed0a323145c80f518f8e1642b28c6c3e910c9462e1f783e31109462643385470b9212228c3c7e1110146167348059099623b42644f0f8e423c3a8c1d1490dc2219a8c0ce6900c6131a8bfce0b1c513a4e749886ca2fb04cc435517b86a20e2a6a4cd9b1c4945060c581a503ad459e7218e28a2d7131c7a587210e1621e47128e6b1c6e0fa41f9886503be435c1018d171c453c3e3c98844a2c736b4714515f8f2621e28b9c587087e16e28a4c87f2292219c8b9915f0322063c43683af11be0ec48b188691e1e22048b588350faa459c8b890a10e7a1f128b3c0cd22cd3e5628b850f0a3621944358059026145ae4228f010f2a45ac432805910d53c3e43f91490322063c436915f22e6458c43386d70d9e0ebc46f83b1071a0e444378f0f108a3d743c78f949e1f063c436819110de160c43488670dae1b3c41a87d51f2a16e40669166a2ef3cec2a54f95831e21b4437858310d2145c287851b10ca21ac7e780591e4204c40e38f7b016e3e542fc516390ce1b5c36788ef075e237c222916322ee22041c6839110de160c73685b90b6a3f6c26985f90a0e380c287851b10ca39a44358fcf1e1e04c28bbc867088a1b5c36783af11be0ec48bb91411a920e448509171229645e63ea85ae9a9321bc2c1861d20b712747d6514190ce38947e091092296145c287883510ca21ac3e280591a1d45de43386d70d9e1cf43938e251f8244248a588350f89458e43384450dae1b3c47783af11be0ec426384cd1cd239b44378391110245ac8b187d522e2428439e87c4a2d71e4c41a8f01203221928b9c87f2292064443383af076245cc3ca8793106a21ac7809175a29a21928b9c87f2292219c0c8826d031e21b48af917310d211141d583af11be0ec48b18dcf0faa45d406a81c7098e1334734916b22ee161c2c2858310de0e441cb88811ff64504734886b026604bc084811120b6389c0788d4910ca102c699505b90fe09b472183051c520e243c2905b1be6376471251778b723f6c2878f2110c945d616882350f7145ce1d880cd05a208d411688790f261ee28b8cffb229645be2c285b8a2db08d43e1516b846a1ee28b4ce1d1c51459e73884451eb640244358e69205d45962c285b2a2c7237c422516191020e44437515f90fe45240c8818f10da219c13683af076220dc41c8f0110ca44248ad915f10d2033416882350f71457e22287211d324534435515d8e161c1c434887900b640628adc6cf1f0544262c39108a0b7416c1de8860a2b3220482d90a4a2af364c6cb8faca2ab21b42c984590bb1454e435851108123b428a8c68d10f2016c687514f8b0616e2687c68d1a1e077c43c4e6d892a1274712513f8a3a3d4a813c4450a32160c2dd4dd781ce04c467a802aa2930ebc1d891490f2a1e4c435914d10ca219c1f4911ca29321fc13683ab070a0ebc1d891491102375c813886b0f721f0482287a90f4242f479180cd10d23fb47688e69081244fa813c87f04da0ec46eb902705a208d43dc5027875e409c1d583b110fe09b41c291491102237c82d8dd71cda373406680d510d2219c390870b10f208b416c8d2d1a32453443283e9229e37647128e371c46076c8a88e6904254546434886710ca110c1f48f4b1b2612228a7c88110c2452c2a2514d90f2017c80c514b8a32141c7fd4dd78e9a1ee28a3c0eb10c9409e43f826d07560dfc1c283af11be0ec441a8837204e452444091470f721cfc6ec886b1b9e21fc183830504da36f48228659217a0b6437580cd01aa1cd437788691bae219c71287b71cd2362421e86a1099a1a6c24a840b10de21941cb8e270212039c098514987761ee43a6904505b1451e43f826d070a416c1de886110ba1ebc3d887b910fe1d3482290bd019a03544348867088a45164338869099a131c6bc8da11b1222141f184891aee151a89ec3d710c9409e13687b90f821d346df9045217a0b6406680d51a5a0eec68c886711021ea43d8905b0f423c8c813913d10b9450e73491418812104c89fd01910c944f643485490a8a35cc23d84cd098e36847f7513b835e18a4436502790d2373c6ec87351c4a375c71b8e690812104c711902710c944e6103820b110544de7ae85490faa3cea89ac38f079544ce67f8882a2632194012889100553b462b7886a9ccb219c24184811ce23d3c47690089d7f21ac2a885749cab11fc8398447215939ae433847f09121b4c36d8d931c49) (ReplayFast.packedGroup 6 0x430686089d49cb339644ea4ec192263b028d6c913235944a68948c60a387470c61851e7a38630b2896d12d1855396672c89be9cbb396472e50c19cb243028d8cc8f2361448e64691229ca331c47284e5398de394a8ddcc39237547065f691c09cdf2f5473751d797a639ba778cbd11de147565e78ef09ddf2f3477751b597963bba776cbc91dd944be5e38eec9c8f2d9c72351db96ca391a727cb631c9d471e5b08e4e9c9b2d7c72651c596ba3932725cb5b1c9539265ac8e48a3932cec8e451b3967247228e5cb3723953f1e59a91caa39b2ccc8e64fcd966247328eecb2f23b9477e59691dc9d8f3b1c8ef4fcb9652477a763cec71655473e58a91ce9f032c4c8e751d1962247427ddcb0f23a1474e58691d29f732c2c8e951e39612478a8f2cb0723c544ae89591e4a3c32c0c8f24ec79d8e4782895cb051d8f3b1c57351bf95d63b1e7638ad6a37b3b1c56d4e5b9562396a7e2cab31cb53bae5578eea9f932ab47754ee995563ba2772caa91dd13b9e5538ee6a3b3476477251eb95463b92763cec723d547665528ec79d8e2a228dcca8d1d8f3b1c539512794ee3b1e7638a5ea36f298c763cec714993b767638a509dc328bc7704edf945a3b7a890d1211db93b6e5148edc9d8f3b1c76d51219d8e28aa76cca091db146be5038ed89daf281476b4ed594063b5a875d0eb1da93b4e4ff8ed49d8f3b1c76950eb94023b1e76389e2997f3b1c4f34e5d9cba32fa766cecd197d3b1e4e98ec71379430676389c09caf395c8604ef399463bca760c8ff1d8146b64808ec09ca339448d64e539ca643aa728ce51235d394e7299120a37746ec8db5129a252449a8ddd1bb237144a689491d8a37746ec7e45129a2523f128ddcc3d237544a661d9128a38347048de51c3a38646fa896d12d225547068e08fb8a387470c7dd512da25a3e028e0d1c11821470e8e18c0ea25b44b460651c1a3823f2a8e1d1c31f9944b68968fc6a3832fcc8e051c397e2470a896cbef225947268e491b2a397472c8e251cda39a471a8eed1dd23b5477e8ef912ea3c32c048f04e5b9cb646d2775ceeb23a93ba677491d69dcf3b9c8f34ee59dca47a28f5d1eb15423b8a76dca271db53b4e4fe8ed29cb339647394ec79d8e3b2a72cce5919813b1e7638ec89cb339647174ec79d8e25dc762893d1d853b067608ebd122944967cc9124a54709ac78ed19310ed418672090609a7334e478e50ffa1fe21aa686ccd11a1940de27a9036a0ef13d483b4ead9d5a21a283fd07f10d54a863ff887e9d2b035474a5207a40e21aa86bce3b21ad42662099098a2bb1c348ae51a18f2a468294fc3f110cd3f3e7208fcea04b01648125031a06221c294ecff310e13de67208f789efb3df44384fb39c763eca7c3cf8710d54a6e73484169cfb1a4c73e5117a22e2192883d10710fd40e681c887ea5333fa44384fd39fa63a926b2cd6511014a5e0d0886ea52b066c437529382fa21b2948c3c711014a3e300886ea51b18e4438528b8aea21aa944c57110d54a1e2b9886aa50b18dc4384e319c621372941c5f910dd4a062fd886ea4ff086443c527d826221aa93dc1fd10ed49e61bf887ea4ef2164440527590ae2202939c4cd10d149c60158864a4df009c432526d8baa21b2935c80110fd49a62ff886ea4cf177443652658bb621b2931c5d710d9498626488689d633ccc758525f9c7e1c0292ec67710f1496e7228784a4b338dc21d52579c861dca92ace3d0d95494e32f8876a4a338c4064524f87922202926c19910dd492e1e28880a49319f443c52479c821d9275ccf331d7149160e88870a48704d44355241827221aa91fc12f10d548f60eb8870a4770e2443f5239870621fa91bc38710fd48d63ff887ea467200c43f5231839e21c2917c1d510e148b62658868a457131c4345229899e21a2913c0b710d1489623f8866a447121c4335221817221a290fc21710f1487671d8242a437086c43c5219890a219a90bc02d10c948560128864a427198443b52118cba21da907c65b10ed458e70e9162a41b08cc3dc4f7b822e3dea905c14b0b2a21b2904c86f1b5a36bc2ff520781d604ba8bec86b22fa04bc08781091a86389a902c8090e9a1ee2901c67510f13c7e7cc8f1f10dd48063e5883aa3ff38ec35d51fd834a06b48fdc86f101e22028fccd231a56424a8fbc1a5035a21bc73a8880a3eb1ebc3d88884a3e71a4c3dc51f190fe0d348cb51639c16458a87acf3b0a913cce79990f49a93131c7a58dcd1bda35228f7c4451d3147b6719813e9caf395c49f51eb958a2b1a8f4cac51591479e5628acaa3cb2c5c58d51e3962e2c728f0cb171631477e59e8b3ea3bb2cf45a0512fa25e2d328edd12f169d44b68968bf8a25744ac6105129a252310a8eccc4f18a1449e8938c58a243448463e50eba1d63212891d1231929475e5628acca3ab2b1456751d3962e2c7a8e8cb171641473e58b8b22a39b2cf45a151cb967a2d128e4cb3d168d471e8978b50a38b44bc5a951c3a25a2fea8e0d12d17f946fe8958c22a37b44ac61251bba25231128dccc4f18a546de8938c5aa36b2b1456851b3a25e2d528d8d123192d398e7318a56a35f448463f51ada1d6321a733ce6714dd46ae2ae85531c5146a685f82bf10c53cce1a78f3310fd469e43f86e11009469619783311c4d468e43587970f263c5409851a190d6)) (q (ReplayFast.packedGroup 6 0x4e968f98876a7470a2c1508e22a74320544059350a73f48248bf539d8a32141c714539b8f0e1e3c714850721e94e66345938ca72f39a491553959c7246929c2c4a127094b3e4368f3d266a4b3a9c9c80f10814e461418e22a71f1c943918869271b0a5c43c538b8f2621e29c4ce811c8a40b29c3d37900b6147c4325385a0a6125c9c1ce3d1c494e063f29064a6ff014402b8882a6fb203c421537b9ac2486a9bcce6902523b429bbc54922c64a2a9bacf230a914dce8fe8842a6e33d0c7b1536f90fe41942a487e51e454db68299028a27744ec44053618a7a4d8275cd34326914a9e31792a71d714dae82b8d32a6d33464820536791023eb49408db325a14d966cb93639bbe38927a2cdf11e894d8629d8e28a6bf1c8443c535d901e21029adc6cd0daa39b29acc14b028a4a0a9abd1f50c4242fa9aacc67234a31929a9d1fd10814d46440934f835221ba914c40b24514d36736886f1c4a051424b9028a697128424b8e24a69315244708546a68f21bc0a69345821243929a1c7870f1e3cea99dc48b26754d06247849b11094cfe5ba81e116ed4cf6543811115094cee2498884a673077c02f9214a66f41d491753358b0a141c2db53339cda21bc0a78d9b2052128471250d38a5a434a998c52d0a623fd2997ce1d0ac21f0c34188849adb3a746b6886e9eb73d6c2228868a65b21b48568e250b26499a995c60b211e21bc0db8e9aa65307747d853279d26410465e8ce51105430e8618876a64b21a42049323888648aa990ce6901623d5c43487252455344e1f992249f2f3e5c6898ffea63f220483a9290a63b41d4440531b839a3be298cc8691cda3d2a98bc8691cda3ff27abc44508963d5c434531595a643dc56a531388aa117c712531198ce3f9c632530f857208ac16c50e183e2438297ac86b021a4bd27a1c72b1e854c3690c930b8126023c7115309a08a1ee2816cf8d20594c1e28b92b4a60b03fc6a88d5b0a8e0fcc93d52c790f2017c80b4ebfa5163afc963530390fe1f3c825518d9ce2020c8c692249ab341046ac8fa8a02f405c43c53019ff6431a97fcdab1b5249a297ecdab1b4e499296dd2db0f813d166c98f44a5f7353c7d052f9a08a1ee297bc86900c608b488d52f5809e49f2979c7e122094bc679d8546a5df42b43f39104a56339a495852dda1323b42975c2d105aa34b478652eda09649ac3e487e71c494b6612d92d8a1a313cc86884e910d20a6c27a92ed10d64bac4329025223641143ca87b8a5d7434497552ed89e643442748869053613d49768865204a4b7488d8835208a1ee2976d0d125d70fa42a252e986a640d2973c7891c514b9661392c318514b8e734806300b2432431f8878a5a338a47fd92d0a5c321fc371900aa5bf39c404185aea5bb21a47ad90a90b5d4b463ee90bea5871ce49614d219a423ea295ac3e90a894b6e47c87baa06f42f443b50d189e613a4434829b09ea145c28785070a32219443590d100b240dc69a807d010a4b6c88d912111024ad4195904525a54ad627484f509e621a414d850f10d64b6c28b8865206e01f48688d35010a448444092ad1e1a0b5c15b85190a0e3c7c8cd8f95256a21bc30592d0a5b7145c43284e910d2143c43584f509e60a6c02c85190a0e446c43f90450f964b3296cc2d71a3248ea96bc2d7118a0b5296ac6db1c494aae36d92aa9d5b1a2c43c50d189d221a414d84f521a23ab2969cffb0f794b467fd909aa59f1f9471452cd9ede4192965ccdd19aa4a4a964c7e524654b1e2ab8e28a58b078c71152c38e6a3892960c86f1ef649a295fc4571c494af615d82c111053b8e0b3815f1d35475e5c98b8f23ae3b8a95dc87908c242b44428df31bda1a0c84f52b98fba4192667ccd3199e4a4a771cba517422eec5db91d5236a2fac5f48ee323ce30dc8dd4f159e2a21a28b0c6050c26458278ad0450d163c5488d52b79cd215ac93e52b5823e4ace0cb9226a56315ac91f52af8c2e181c8b052ad80fa021471152ab8da6389272cc355232d44868448f0d05ad43ae20388849dbb2e6c5da512797362ec28dccb79170d39265bc8b8a9d8f3b1c7244fcb9f9639228f1cae923c5478657491e0a3d747ac56c51d994ea2a2a8deca75152146fe5278a609db7293c5334ed39da63b6a763cec7225744ac8df91bd23b246e48db91269eb33d644344d399a7221aa8dbd1b71dba43ac8904ead89d23ab2875ccbf21d545068a088709caf395c72c4ecd9cae3b3272ece571cb939ce72b8e729d8f395c763512b9cae44aa8dfce57237d46f672b91bca3b3395c8ec51b99cae46e2893ce57224d46de72b91b69dbb395c76e51219cae4482875ce5721d5430672b90c0997f395c65f4ecb9cae3b2a954c631104d4a9e31887f8a54b18c43294ebd8fee1bb2761c82510453b16412859a9c5f20942b34ec990421662660c821095139861d183609cbb39747304e739cba27a2765ce5d1d953b367668e72a18343044f24e599cb22792765d0c113d539ce72c89ea997f396465f51b1a36232728e1d1b1193539466358e50a37746ec63151c1a382470a771d1c1185d39be5e08e6ea3af2efc8eb51e9972a2ea28e4cb951755391e7238b80a3b7476c5c051cfa39e47228d9d1cf23653e067c091b2a35f2b8c57c4ed995c62bea72dca9b1cb53f1654d8fc49ccf399c5414ecf9d9e3b62730ce61235d) (ReplayFast.packedGroup 6 0x1e5c7819200a7eb14643dc878728e24fd2676d46d10ca47cc43587cb019a0db41bd8ced038651dc69692db0f7621e48229473052e4b1c43b4d2d8a32141c43581c300b203348a58fe72092220494891251a5a0ad495694790f2650a443c8d07052e3d6c43354798f7251bc422904527b64022a3bc5070f2e1f043cb8519209244941d78f2699db146c066837d06f607648d0913b26121ee431e875105a21f2ca374d619ac633cc71354738d264e328f9d46d019a0dec3ca87b923e621dc1838305019a1e543dc91f310ee143c432947528e641144328e7710f20a5c02d81df20320b6c90d8d611a5633b47135475807e1512a39c0cd0f2a1ee482282d10f2a1f2ca3751f3a3e64e32676c8650d1a21e402d869310ee077c7d18d17255a48546769216a8db51b44335471a2763cec904886ca8df0a7414d883aa8db0fa428b8544a71b1a54345938d05a151ae6c98ded1c4951a62c18fda9e3b09b478e54678f2a1e5c91f54658f9a0d0c43f5463a0ea2204309860b10da3cdc43754618f2a4eaa966cf3b1d023a4a700c7b91c024b32a2fc32b0f81517622285b4a8b721a47369272a8b321fc36987e71ded515e89d91fd1ec9494e80c887924a648440f690451a6551562aa854f1109514e02d82a7201151463e59392a89f3ccc3f08f109aab35a46aa544d8a1e3c82a25c4510a2e16eaa23c8670886511aa24c86f250223c4941544787d24892893c1e70c8221da661cbaf0cd62eb2757d26f1d5e330c4414f0990ce0fa4784520f8c82483a776d12f1dda4f5c8934ecf8e16397e40b883ea417053c905886e9ccf398c5388e669cbb4f3472e89fb13f2397c76753d797864f5c5e2544598124a8c605544398be1e5c62e4e639cc6415e524851b14954f36433893b07e624e2767ce731d9d4cfe99f93cd10ed43263ca94289ba337ac7124dd59baa374486453b19cd24ec2a13c3f1244951061f485110a8950a6a148191288150a6435886728761e4c3c78787271e50a443c886d00c6451ca13916b282a38a49178e0b0f76415ca2182d122364a8c27484c32449510e9d484f30e8a4632a20c86b10ce50ec3c9878f0f0e20cc43c914727b94f8e99e93e310dd4f768b5854727ba4192a0bd343282d4006305863ca8731f7c935536f9e764dbaa1dd43b10da50a4433543b8f2a062ca1d8e1510d61e5ca1c878f0f2621e44339147284e40848b58545234638a47218e0b0f76415c14b9000a46f231c91b5001a04221e4031921f1a6635bc80080830a2e2192800c16f0a2e051c43290331c4d50e6435943b1c2a062c3cb9439067a1e4c3c7912523fa21e4917806310ce451ca13902122d6468c7148e431c1e382c9f0886f101e40041a68f11286235a40a38e26a87350e4433543b90ce50ec041886507d2145c2a2543f8f1245fc96d543d8dc650f2a1dc79528754d6637086e9283d50eea1d886b26b2219a9b5d14b11014d663c98879054e451c42085ab0a8950ee435943b0f2e1e4c43c8063275a219c8a387870f1e062c810942722d615147ba816f234638a428b886f26b2382c4328f7b0f7640cc9b5543d8dc21ba4a0f8876a877219c84a943990fe1f34970904b10ee1b84374941f0f2621e278ac6931e29405e80b8878a86f03a40b7543581ea3f3aa19cb7503ce2ddaa18cf3b2861509e2a485472692146ca13519fa33e21baa13c86500b6509aa18d3891d35405e02d9016a85f0e44788542d823221baa15c3752095451e03183e9228e509aa14c79510d61e4c43c80632686151c810942787e221dc1f494269d972744765542790ca020ca12c3f307d2508e43281df242950867408548a0db41b4460921ea83f08b414b82d0a83b21b489d926724da16443f093509b3b0fc443b52d1a5a222026cccd991b3a3eb2a0dc86f1ec249a2a0ccd531d35505e4369415a2761e1c904513ba0ea44eaa09c1e110ed40ee153903aa82321ac94592870a2a39a490a540f8b1a16d2a06c4090a3e3b42a05c32720194f4641493d09e8f37bc42488511e8d5026435810901ca49026c8d22b1b2248b2a03c86b00be481a8f6d1ed11055016434840908a248aa6e7cdcf1bbe39b2a01d1a51e21500608892949baf21946eb886aa7ff160c79e52e9860a4ba29fec305069240d29a2c86f02a64d129fdcfab1f82373c2d75209a3fa06949045391851e4e429efc72127be21e29fcc10f21c94fde0f28f78a7b30c9c9ec53f590e21eec7b8914b11024fbc917934fa00e4d3a9f9cb8511862e0a9f8cb7503da2dda9f7c87127db06b491753eb834a48ba9f4c5070b714f9e3e58fe0a4730d4c91c53e593c2127c4ef53e3950e3dec54253e1a4fa3e1c0848e26a7bf08b49ed5209a73e482480193dd9c1e38a29edd38f0e2e0b429ecc307067a03b4994517da2fa0c84713810901ce490291cc30524714f5e5d788cb17594f5628b851b27a7219402f923ea7a322047148ffb0fda42fa9e7c7a1218d4f365ba864316ed4f2e5d78bad041a082444153c9a136381c7b15251a4a2220a9e3c1ad10d94f167039006a7874e8c8419226a7833c5c7c193bf9c7a420a9dece69271e4ec29ddc5ab10754ee68fe93a1276f3cec43653b5a3fa210277ac20f04223bd29d9c86b26f23b449d8c4c520114ebe6a58d691c4d4eb680488b301794eae7fd87c0a7534e3c3898717207621e29d3c6930f75)))) (q (q (q (ReplayFast.packedGroup 6 0x51c74d53f1a7e24cfc43253b98102388a8ddcc3723754d8652e936114b54dc6440880f26e14c565698ad5262a163c437548d8ab2046c4374d118b1616da9c6c86d24ce23cc9315169a79245a484d507390ce41cc47690e2a92351f4a48887f0322219ca22904507e21a4c345939910f203349c6922f1a22464c132913b1e2a111491284b1291a143c28b85190b3e21ac43280630106151c05e908327723eb2a46cf2f10cd524643387cb0dc651f41f893cd10120334349868b27324e3478a887906ea111491284bb097a50ec3e0883b108a381c892907f06520ee2a3ec86728fa0334a48919328e55246a4880cd291a219ca22904507e23adc28785170a3221ac432805927324e34732911b0a8e34447ad9225096212f4a0b886d031e4a94a0a922ea82f3cec2e485c10b6a1f5c8568e3f10263c349568fad012a02f2952c18f23ee48ba75bcf2f10cd51260c793eaa77f4efc7124cb78fae42b2673cb850c962e0a664c7070cce497a708c86d0b06499a8fccdbd24e9342e869854aa923033443383f10dbe1a243a8948b10f2489478482971ce2219402d9008a5c736d4945548f907e20ec9d087d528e1522e433844509d64892a46c29b10ce511482283f1019a523468882d105aa464ca458445244a438c26f84bd096212eca478ead25c6524487e85450282050c28d85170a32141c7ca854710ca35dc345868524a6342c90f91f91bc638447118d0119924ab47148e37017a428c673908319aa336c441886f1d4a205465b94491d6e11ac952846ca923033422294910b5e3a5c28c850711023fec2a394170f81524689d82d50fb21f2c3eb87d5105a0ee443f8f65077e4bac4408e371c4a1cd49e4909b24be386ca388e290a0e1532a45c867208a0a6c066948d2916446c734948f0896219402d868b10f1523e435850f1d3220d4768548d90ce0fc436f86890ea221e49128f091ce21114a2988649d5b0ca475650fb88b643eaa22c867288a13a42798f4f1e29522e43483f122363d6c9715489831e06940ec4f1590d2411478a5487a2c6431a78ac68b273221e478a911b10d639a402d879510ca144476852e380b2219428b92e29e330a4ca3790830fae3c648564d5d9aba40faa42c25b056a0b4a78cc86f0b063c62a41c18f1eed5206232886c9e3b36f492f547fa8aa4a1aa04d08b05b142667959098a88b219ca22940910d651f431e886707e21a14a3f939928e63d6c78e9224a8ff151c6db904510ce21a42229225228a464c9ed547d90fe1f2c9e6540990ce0fc4a044d5f852e40226aec2932105502628785449fa33ccc6b65069a8ca0cdc41d51d7869a41026c8c6050c163642a3dd1f1110143ee23490fb26154f3643f86e32095341e3a382d0a88b219c1f881cb288a21fc74a8f1d019a1b6436888691a0e18f49e6868528f621b48f888810c2e18642229063253e3fbc6bb8546a8f721a4433860f0c221114434886720c64a7c2308fee9b2322048f8886ca79b3a5447b8d0710ce18f4a2293cd10fe3c7406686d10db20fc419b9465067e364443c823310d2219c3428d3105321c2c16c8e251c6e10f4844906311024a7c6d284570c2e3fba683c867288a4f3443f8e95019a21a436886d9039a07140e583f110d6341ca3d8d9110f2501c43284432042418c91f8e69253d364619b946510d21c8441d90950ce248b46c891d6a8f721aca3d833d067e21a436886d90c7a41a44378fd11c4e0534a048109252e39a445193851e9648b443c843d1ed13f467e8834906a63f0e440861310d93f467e88d4b0f2e1f047929125109a3c42a3dc3211f5e21e2834c33d067e51941f886050c1621b444090691fa251ec7e18e271aba357c7884fc3910235446a58fc31d364a4466c9088a8f721b40a38e9b1f1a151a683c86b10d2219c36886d910fe3c741f8844524f2465c8318d4d253e18f48108e69247e490469f8d631c4e502443794798c0a182c770c86d26d70d3444050df863e437a9eac44310d14f369e6886b0a1e219c1f88544a79b511443f81cd0396219c1f88e951e3a23dc06686d90da221a42229063208a1a2c43c93cd06520cb43e093d524e61c9438582d91c4a42b471b8d9710da16d472d936b0b71396e43f8eb3056a388c1a091f0a7ab1b4436c8d9328d63e746fa883ea53f4a7c91553cda79a4f542a2512b80be21929e6c50f0a89475e6fa8f9ca53f51ac7a5544590ce1b8c74a4d5599de35527d9c3471f65350e34a869305a135869208d61247d33b615882d6a3e7411434682d0a8db0dcc1be80cd28da21948f9886b19da1f2c6a19477288a020c0b7920b253e16eaa22c7cb019a51dc2d7929f9eb6219a6a1c0cd23e621aca3688650f9633b46a180eb01ce16bc2db8545253e40142a48877101236bc1828e0f1c4e219c7228f5b1c521e3ca375443a88651148eb5057a0ae4f3489551b7a0ae4f348db4e679cce396a7e2ce671f89395e9e68e569d9b4f3476650c1a79a430265fd3cd197d3b2e9e68eca9db7415c76d4e5d9cba3b82739d3cd1ce54706a2291c0a37f415c8df51bba88646ea894d4432251479ea2291e6a25b51148964ec7a79a415c7634d2da0ae294a900d05714a9398e7318a6ca7eb3d249174ced86fa51b443291f310d61f2c02c80cd06f633b491793f528e621dc9009477852e457ca375201a08a0b4434687472032) (ReplayFast.packedGroup 6 0x342a7efc86b08263f7a93acd7d1e95342e39280b32455548639291779e560a6c915551fa432195c8315465a1ca34d494b545397324fcc5cb5525a68621b2742c703101a20fa7d2d0450f71506e4378dfb102a506a874d0e91f4a21c47a787cb10fe0644742952510f216ac2a4854510ce21a48a383e910d62194041945321564e3c3ca948e9f4b43a4434952510f21f2c2d58fa510ee3cbc4334fa59e9e21fc134941f09e6219a874d0e909d6219a874c7cb10fe43a47d28f4f0b561694a3287d70faa547c43384e909ce137c438922f1fd24b740d291771e66465c1349520a2ef21b4440887110d64994882917708e642b43c693a12516458c2ad8d0b0e6249d2a8fd4652a4a21e43e5887f21d216ac2d2951ea1d30644874551f9e9e21fc43384e910e248bc96e951e9f4b3e9443884e910cd3e967d285a50f9621fc0c892dd105249a470b8dff1e9e16ac43384e9245e51c42a452dd9e9e18cca93d13b245d3e963e5887f0322549443c8f4f0b561694a328fa52a4e4b7491784e910cd4b7643f81911e9e44ec433951f9e5e21dc134822d2a3e0a0c168552789d6219a7d2c7cb10fe06447a78fa5245e13a44334fa58b4a16ac3ea8fa52a4e383c76884ad25ba4a2aa93c5ab0a913e96435886f1d7e3e947b08829095a4a0aa43c5451e5e544296ec7d510de44ec7d691fd0f82458c803505b90de205c82d4f3d902a203c9b58f3caa13420c711886f012e203c3058facaa4b51942d285ab0f961f54a9295089cb321fc12d8e58a73f204c8565525aa4a1e4c7a7887f273e0644438886709d221a40c6886d02ba4b746c5c8711d56447ca3186050c2644946c5888106960ad46c752dda1524b729cfd39f290e21dca858544a90f3d3c43f826910ce465c27984e910d215142a490250f2640fc80492db0f72458c822928b05a603ac68c905521994e7e7a7887f10e248bc89d939f10ee09a443391971e6615142a484731f7e44140d291fd290e49a29cfd50b0a8954262d588652a1215126c5c86f0526447c84191252051549643f952504d2219c7978876aa4b059c8cb95250106219c43283e90a8954964348f3302ce3d3ca928871245e44ec2a285491b1635cc43384df08e63efc88291fd034a49a4863886f273e3a34997552589d2219aa91cffb1e0954867978876aa3f21fc8cb8f33204215141f4847310ca44140b883552a3b05bc9dcc08b2771546e43590991da13d3e7a78866aa331f9479e55179e5621aa8bbc86d1e764e34433847322ed545634687b8a5bb4b744355513a9fa2202a88d42510ed3ab675687b89a7321a4392945aa403219c36984652431417e3cb905ea577117495d4f158d263c529d9d38f27654cbe70b932ea1bb231486e4e639cc62a0272ece5d24013d3e27a8f4f10e145f602f917ca87f1e44a1f53c3a78621a2904d13b24114f869f0886a9a7734ec69c550f87d2219a995c61326553afe75f886aa5b34b6443f4d499a9221a2a64d4c911015386a708868a9bf537c43452a5a54a21927f4cfe910e152dea5b887eaa1b18d44385453a8a621a2a85c3f110cd54261f48866a81b503443553fda7fa21fa984c7972611468e3ca91a29ecb44ec7b24cc99026332295bc51b256d4ac628d92b0aa0f114c3e891feaa0b47d496d5503872a0ee2a80d0f721c953fe36d91fea9fb21bc0d4839121c953ee2e0854aa9f31a443df52e78f224b9aa7bc68d0f721e447fd92daa9eb3fec96d54f387d2219aa78c7931075531e5ce8b9f298e2e62a77c60b1b1d41be438818f20dd53b60c791f0a9d71f7c40454e99bba41929ffd3ff10d9539e3e587d9232d539643384451f3a509aa64c1b52991538e1cd8e269ed71ca47b554e188a2102c9155113a7e2444c43c54df89d2111491554dd9cda4c5c91687091f55536e3ec83ab224a210aa6cc2692541535e43484eb24554f0638b93c110d1535683a817926562202a68cf3329a1534e8928840a9a344944258d8ea99f219c1f8948aa72b4e547f354cd8f2a50a26c7c88120ea3c1aa50d4a11b1e499aa65cf271bd620eaa64c34d1e2152fea5f84f309d213d478a919ca98f2e5c9f991b8a1f30ae44414f0da90a433416882d505623c326cacd9521f1531643690ad24c5530e88f82c5224a3c1aa60c3f121c54f5e73480631da152be383883ea51339a402c92889c5b025c71654bf90ee52fca574ef19de247045f48eefa36a3bbc9eb8bb2a97f09a437487cb209552f607b8548a97708d48ce4da79b4e36b494554b990da18148569266a96b1c1c72f54afa95e21e427484f50f9652d2a5bc7df0da63dcaa5ac79f10d251bc8f9919ca9673b4445c8578a96342b493654af90ee13cc274886909ea507aa56c2b729594bce979886ca95b0acc9618e371c4552ae89290e49dff147c77f50aba15621a29b4cd1b26d14c9643484e9264952a63dc94a7a732350aa52ccd51c45528e7048e0d217d380e7018da71c5152869328de524cd35c64338447243235c4912549f8e2e20faa4ec869201240fc1529082a9371c5c4345499867e099414781e921ad525e73692829a5b27844ef93e520a621ba894cc35225231a276fcedf1a5944f60ef81e110ca238c89e549583da21928ddca870ab22a128e0cbeb2382479c8dd5493888e3892952c03b001e49c2a0bce0f1e45399637188669d6f0a0c15882d4a67f)) (q (ReplayFast.packedGroup 6 0x458c70588811c52386470992530d161ee2929c7d910f20a54194805f07721f5c92983911bc6525c437501b906a1f0298ec60b0c794fae9f58870a69f06b49a74e119c2221a498e8871019a406aa8cc86d1bf6546280dce11263a0cdc0b6901b207621fc86488672a8221e43cc850f2a3540ee81d8870a19321c4435903b90d240ec43c90c92a2a1ee482292a31aa5406e19b901b209554167fd87bc9c230cdc43f8e1110f2541467c88672a831b8495186e310ee0a54aa04cf9866e406c8255505866e406c82588671c2221e498e8871066e21fc732887720360d140b6834702d605840b495051e9e033467c940510ca077c28794ff088a1b8495186db245649cc2dd945b1cd20a5406580d3234e08b4437921b074e0b646808d192666069c7574cf990fe399443b887910d60ca4433829519f2145c6665505aa0a21c2666c3e90a89541643f94ff2a0a37349c78e6510ee03347a78879199a48cc73494870a1e10242dd8865284600fc83185c10a95521e43f8e6510ee21e4435832919f246444334cf9a29a2192919d233253e16eca25850f10ca21ac0ef805f242a00fc8314ccd90fe53fca828dcd271e399443b80cd1e9e21e466692331e9616eca258e6d0a1e2194435805f19f13336a828dcd271e399443b88791cd23334287948710cd33364368f4f10f221ac194927d247e358c0e08ccd1ab240547d44ccd90f2219ca1290fb20c533e643c886b065249f491f8cf9199a07046b1886f25e64f8428b8d5910ca338c0ef92c7044e3abaa82c44510cd53fe3698866a467168c6a451958032389a7f2c1ad1fc93846708931d10e20334708931d066e406c91a887f10e2219c37186e1254621dc14d919499f7141c28c8ffb25b54bce6a39544a20721c494e923d2282220489d886d22064bca708d31d10e20cdc43f816102d605b480d8e1110ce11147fe905910ee33ec440923329c253bca7f849d09425412a7fc865245639a44338e6b007e48540f394ff1a7553be433887f0da648646f28ef69a77516c69d8e24a46721fc433871d24661b4c7b48e6d1a77125ca82c86f03520e448144cfb866e21fc7088867088a3ff480d8cfb0e1239ac1f183ef088a3ff443f92350da63da424584932a0933ee19b887f1c22219c2228ffd263a21c40b4816102d60d1c1a2901b2456104c91a906519f652dc6a386db0fc248bca2d92db10de452c9c28d3b2a8948ce90c92331bca51aa67dc87f2096419436986db1cda21bc8c3c1a50352461c436531990fe4cbe370904a9c234c7419b8169203638444409235265e15148a592daa65f11f44334e119e9e21c49f6929925ba219c43f904b20ca3774436886f0b06137c273902708ea11f436d8e1127ba39b4298852d265e4a3a68dce1d1c3249a268cc86f270a493266accd52051469e43486e30da6111443b85bb2a42450c6a455399c3e4a3aaa2c86d1d3640b42a4526f9d4a2254937531d866e406c825931d10da0eac19b887f02d205840b5834702da0d1480d886725c21b4c95186db0dc221dcaa290fb2a72469c7a78efb10d23464222887920c608b414a942505b239a468d93192051469e43f88670db621b487d86e125c221dc9518d471d3641948d38cbd10ce1b8436d92a30da613a42228f9b0c7a418c1f481d910ca33ec01f94ef20523dcc68d888105a6214c82287baa9df0fa443284e929de182c674888121120ae466b8ea71fa639a479c94dd10f154e6aa2833710fe1b84951931d10da05a41a3816d2a7205d40bb94d52a2e18f2aa2c33710fe1b84951931d10da5514a9c8f3710de183431e8eab09d221a414d90c91f4a0b42aa2c33720364c740b481611a8e410268cc86909d2111498b8ffd10de4e148144f73a1ca40a46aa8d1b079d545e27491a6a63b4c7443b833720364b8443351a790d20a6c9108d1b05ad4c7698e83372036469c43f904b10ce13cc27492a310d20a6c1689359208a21e43c987b8aa874e0443f4d5385360b428cac2d1283e21e48ca90dd8f3250a28d3c3ab02c23be48d390dd227618f286ed0e50c0a18f28d3c63d1df24c7489d8613075618140b0902910de469c19b887f2036437443386e1209543764338881068a0eac86e8d8f25ae354caa18f1b2a2d43761a3901b056a422484180a310d211147fe927310f24e3c11690dd05a1469e77c931d07560cdc43f8161068e406c31e913b0c2618148d39029110221bca278f11249e3dcc68c90892546420c43380a310d211147fe927310f24e3caa051a790fe44eca2791a710cd550e9c7829b29bd4c7619b83ab203621fc98e87e120c94c76a9c8f4f2636351c31e8f1120ca172c2a493490a1e141c28c886510d63f9ca2f92db294b501c43c4d1b9a5e346ca525031a0ca172c2a4531b9e9e4c6aa9cd53920624c72aa0c22d05a154fe15a82d6a0eb06dc83a886d0c522202a9ec86d261a4102a9dd0450d1a1a2c81b5031838a3d3c818953910de18a40db886ca8c7070ca318eaaaa733d3c0e2928caa6f1e2c3898844a8333554a0c524ba7124d226b3cd6b1ace492a9eace6900c64f549155535a8f24412a99c713107d47ee1a6814523f554c6209922aa0db13a431e4d6390f2358c6b7906caa5f09a443b83f110cd43ae20090ea9d5b1e5c756552d819a0b6aa95c7d90b5d54a68ab8e249bff1c2ca2d4e1790ce42b490c4d0b9cd2) (ReplayFast.packedGroup 6 0x335c804886b0a1e409283bd1bb2996112c4328e7120ee3d5c812850f10d541de83b8ef8a99721fc227843f0f261f2ca658e250da63a2aa5fd4bf2a1946ee73891bb0f263374a848e691eae4402a84d0771df1337614d844b10ca111473880cd19ae4024435850f204946eea9a8445089e39c43c991bb019a063c4368cdd2a12402481f938f28ee0a4c2d087d519c621bca5a94dd29733ceca5c4cdd9cd23d5c88051bb8f2646ec7348f57220146eea9a8793087e113c8dd84451ce23be47a79009207e4e3ca3b82930b4e1f54671886f296a53747128e3d219a33747c88d8b28424b2a8ddcef91e9e54247348f5722015426222844f087e39c4804903f223e51dc14382930b425422a9ac4451ce254d414d91bb019a335c80487931cd244028ddc44b10ca46ec8da90250b4e543423c92a0a36b54d48da8e7120ee3be28ddd1bb2a6a0a6c3c991b5089621942228e7122923d5c812886b0a42142c77e8eab2a76536478c886f28f241243de4f1991020a6c910809519c63c3419a93090771536614d953b0a1614849695149aa6a0a6c2228e711df64022a61c54508f6412aa9ad1b5089621942228e710f2654d406694c3271e40247ad902510d6169c8a491f30d164a8ca6c8876a987112c4328445089e10fc738883f10761f642d385a10f96409443f9009207e0a1c149950919c62204a61886f1e660d341a5947910da3c648825535a36a1e4c77d9535271e39c49d88f5b220154d62258865088a113c21f8e71107e20ec3ec85a70b421f2c812887f1df23d3c2379009207e0a1c14995091102338c43794c31e660d34a9a4ce39102025467154c3a986465aa84c80d270654226aecd5d20113e9668e90c2a4a351e478d886ea1773c6c94a55338f2654ca8ddc68d0f261ee28dac871019a48baa21c5230a1a38a28e0d33317262e3c5d38bbb23aa39bc8e0944317d2514c8da4e67869a3a6a782cf051c494fc683c92849a43348474d4ef1a6663bc2776c4ef0c79484613492a32421341e822938f1a0d3b7676e8eec9de32ee477850b3856a42ca7e2ce631f8a4fc44378e6723762a7a9f8ce631f8a399c99e8a9c9cc739745388e62a227444c43b93f1217621e27e2ca971f8933f62908f978f9e16ba97bd08925ad4ace87d8fd6a27f213444052f5845208c444154fb8f2e0ca47934f5d90d6017c7904e5d9cba4b165128f4f1445415601f9055258a4852a19c543271942ee85d943310c9485e90b8cdb1c4544ae2c1945caa2f375c7135339a6722192a4bd4972a2e21dc1d783b11e3e219c89581c71eba53547878517229a21927aec8772306412c1d888671eb63a641d78f5d10de063c43694fb0f1e3c0499a85af0a364bd2a7dc869072222041d783b129f6141c7ca913f256553ee43483b110ce3d6c74c839111020e641cb83af10ee16e42c2913f2012489c0cb927d29f60fa443280f1255a008401180e71c4e097c18281f51f2544fe031805910f2219489f953b2a0944aea4b83af10ce3c7c895886923364bda693c3e929f753ec87152f799ae16ba895d4d523de3c3c28d8517247e44ac43c4f5d831e21b443385831eba51742da8f590a36143c7ab81c7247d525e433949729aa4494a8b887725ee525c43394d5019a21a2a4bd1252a2e21dc28b8865292e210c4208797271e4532870c87703be0c1487090c31f26089c01d8882a5eb21944348059031e21b443b87970f2646848d1878725ea21e40e381bb0282050c0cb8e2903be489c81f90151c86349c956803f27c2097c88b83071f263e5c67e8d171976347c92852f790d216bca4b88411ce221e49c793a925ed545e433947d2799535622285aea5131e34a6e4f73889621947ab8f732511537640a883e9e733d3c831516f8a0e45ba7e9c86f0b0639b47d64ea78b0a4e3266bc0cd05363d6a674cec1003646b27b9c55110d534ee1a5923aa7e72e4c5d28ba7172e4fcc5c6512995e23ee2896d2410326489a8f3d1e7225a30dc8944ce381364224711951f86963c1a80ad3430a8d494e2e185bd1ec551f6a3e88790d161e4c3dc501b9c3220faa67c8670dbe533a9a8c817101a4d42a3ec8670322521c435818f10da4644432805f1e5e14641f885471e764d0c3dc87c128fa3864434844520361f2c3eb925306f240547a781c72a3e3c8485683290e1620fa80dc867088a16d488488450b821c2c7ce9072a4a706440c7886d10ce0fc42a39343290e21ac8c888651e5e1ee4a3e88690a323cec3e08e1922d61f5c2ce92532546406c839918f107d494e0c888671e5e16743ec818f10da0fc42a39343290e21ac8c8886500be146c3dc947d10d211143e0914b1102146479d8e1924760d2480a8f4f038e547c8c492411e42494c979c3271e3540568228de327b620faa43c50f1e5d48ce22c8f9c999b1e4c3dc5243a3fa203c8929403a806220290fd21f1ade490aa4ac643292954c643487212a6136a67688da9250d4cce5f2904517c53466031886aa34f44ec8fe8f6299f315246d785b89aa748c40ec913b0c7954563e79246a82f1514a0b8546aa3738440b750c9863a389a81dc0e91c4d52c643687e71b8e3704a58537ba6f634ca70ac83b1c2a2102a4bc84111f6210a806cd51247e34fc8064de38d16350c14a8878a36b2e248da8ba3176d494e3eb905b2159406e43383f1088a4a8c871901b1ff6))) (q (q (ReplayFast.packedGroup 6 0x4aa6954841aa65f4cbc43f53f1834a4fc266ed0c7246d4f3e0d4907527424f3c4404d1590da21fc1aa8d1520694dd679d9374aa1b189c312918a9f935374714518da31a219a942d079037e4a12775c0ff1d3544068808eea9cc7398c7e44e8ba2023f2272ece5d14fd3b6e72e8a7ca0d741ac53e4ed39da63b6a727ce4f1d153936726950c9dd73bac66e4fc99f923372774cee92a113b9677295089daf3b5c9625055a0aa2192a08c63d245d3cf67998f3ca5734ae443f5559aab221baab1d563282145f68be886a9f4b3e9443f51af89d246baa0ac78f2829561eac38870aaf755ec43851aba356219aa0cc6e110cd36b66d6887ea34f06b48d35535aa6a21fa69bcd37283154666fb9518a7db4fb4438541b9bf2506a689cf4f1a254c867a79320ab17411434d4cdba71e0ab2ab8d57110cd5526aa4886ca46f48dc43f4cd199a2336aa78c72129e156268928f0eab0f181475551e795da29e48f355858d9e560e36b8e24ab0307bc441557f8a3a1512abec7930f7155ee274928caaf3219cab892250dae42b2abbcde51ec54fce5d293f3173155d687d8fa8aae732648e154af901a52ba743c6e11d0d532e43c8bc3198644ba8ead1d52995471e8e38e8a9cdf2e747375571a1c623bc831507789e655b276ec03f1cf93bbe7778edd20ed4af62348e249c5738ac95e519fa24a467aab7c47724c555b6309863caad743fc8ec50c193a243028d5c4e508ba486275fc86b25163afc8d555699cd234caab3cd171f4146ae8d590e4aacb39dc43c51e7951e3b9a999cffb0f8144be724911317462ee45d98eef225e41de83b933323cd558e435928711ca4a2a95fc463257d55863e585aea6ab4d5471c9310aabf144c2829460a56742b4959543990fe1b4ca1c53b1a71e4ec2aaec78f0f0e4f72aa8d55123bd4ae695c8e28aab7219407890332429556678d8e27073643928dfced3237d4a9e953862aa2ff1ee43dd916b0a8e384c3c7917ea79721e45e293cb23813b5676a92c4aaaf382492a55559ade389a6b1c3211ac5362e3c98d8aaaa7423c4404d679ace389a6b1cd6324f938367068b84aaa34794aa7ca8f1dce2bb29fcc39727f1397e3818e5eaa9b39c428d88e726713b0e3158ebb1d8618b28b3d1671e35552e08c8e26aa933f5c45d8ff6aa8f3e0c76f8e2499db0a1c6764f199e364a5a8dfd1bf277e47826afd3e51cad43fe76991bea9b35364225886521fe21e402d84451ce2357aa6cc44b10ca43fc43c805b088a39c48d78ef8a29321e402d8297203146d6a438876aa03540443751af9e9e46ba6afc0cd1abd46be14b90089a53205469454bfa97e21c292fc66d24bd3dae7b5951ea0af063ca3d551f91020e44a8f521d84ce487276fc80d1081531e7fd90a49fd721c42798fea9e4f422416c4d359a6a21c29deca8702162a12716c879064e07ac699521f90d621e4190921e9b5b0d5412f90349f1f35f47c74fa590ee097c7d290349eb74a8c37090349f234a5467990289c97392c7c88b8f1de13dce711908904b20b62760c865235a3b04008801711053bc67248ba3222639be5de8e6e99d333a443252ef90da4bbc7124e6f9cde3bc26c7cfcd238b4714a864d3589e63be287cc2bd21f1362e389883a9dcf3b9c6c551bba38a392ca8691ba9a23141c6884d2f9a5e34d46c754a19c963e42a5ac26703c648728ddcf9123813f8e8fe81a91fc5335e8ef91dd164a478499e93bfa3b247aa937d26f10c93bf6436880d1df943fe2228e7121fe03349df829b19ae40244358e690f3240ba9dfd0ff277e46ec44081a910de06b443685830f2644ec0668445089e10fc73894b51c4a52848568e3d1f7e383c7b990091eb639a48174f7390de1114738938f052651dca6e85a70faa38a47b98dad207e38b494751bb8f2643fc0668e71237621bc4078e75223e4ef47ad902ea37743fc3c980cd277e111473881a5237640247ad8e69205d46ee436913b089e10fca3b911f0b424d4477ece25215a3bf287fd3bf10e241e4755502fa05e21aa77ec7f122094efe9df829b088a39c477e886b0f323bec8048e6921fd3bf69df829b19ae3bf47ad53bfa77e21fc8dd91250f263c9a889d113298d4b169628edea62b4c549629056a36f4b148db4ed3a58a3b4a723d1131c8d46e688991b89c93444c7244ec7a62a4b1476351dba226476a8f5d31523d53f167e29315235d3b6698a8fc51db1362e98a8adc9f23444c5bd5333a6662f9a731ce63152d397672e8a6aa203398c54c5509a62a2b7a66ed31515c154368898b7c9d17444c5bf5077a6662fa2a65d33317d541ae72e8a689eaf1a2c3df53bfa3764efc7ab886b0f323bec835829b2a761ee2835c86b0f3239a489288430b4e3b429dfd3bf1ce2111414d9009019a3d3c77c53bfa376111473893bf271e3bec8044fa784ce3e9a69dc25f1a7544de3dc916b287e151a9dfd1250f2620fa91bd237232d54d61a4830524753ec6199830703ca0c940788fb0a37746ec43884451ce20334a9a93bf20123d6c3c98e6921fd4efe43f87930f9651baa9ad5351cd23d5c435879921fd54d6a9a91bb10e203340c7886d03221114227843f1ce2402481f938f05360a4c3c9911f277e338c437883b102a169c89b53bf9cea20349df886e99b7219466d906a9f4f078c7d351bb889621942228e712376532c14d9077019a) (ReplayFast.packedGroup 6 0x1f2c43f90d110de43dc85395b5052644944058ce2a14f507c43c91f30f714b7e4338f2f10ee44b43e5887f21a2507c43c886f29b216e487b87d51e6e1f0467c87b91ff641148f988812166467aa91cf330786184ca9152d98f9621fc13487d91f864b627c2cf8510f144b68968efb26b144b6a3b94bb10d621bc77d912d25be145c283851910ca016404190a9017a529c04a90a704d24f7c68652df9df651dc86882d1208a1ee2896cefb10ce5364a3b94bb10d621bc2d78f010a36141c28c886500b244b4a539009017a09a4ad593df214e34367d3883aa25b52ec437886b28ee219c77d94d90b5e146c780886500b244b42da90f700fa343496f92ea9a1b40a468692dfa08a1ee2896d07928c641b48965419a24a0e4442154bfa0f206a475552d3a17a21da979c06324824bcc91f54bb8a1e52ea9c0d38110fd429e85392d2a97752ec43f94bf28323a22a5fd4bf297621fc3e58795019a51dc96f90af27ae4024812863d1ea615e426093b10b76178c4224f538bbe17942dd84c31089409625d84b9097a15e42dd85ef10894f5e3ca94bb10fe1f2ca5f92df28ee033473493d7204a15e443c88650aae15447a992a11c524a8c8f990651c0e1f12857c795297621fc3e594bf25be51dc0668e71215e16bc433888102da182c98e90711de641b4a5592f9223552ae734812d1da14b7ea5d887f0f9651dca5f80cd0f2a21bc96f94ab0c664c1cac493ad017a219ca6c92e129aa21dc85393df283e134c41d909910f15626a5f94bb10fe21bc7a487cb0f2a39a49eb80af296621e4ac49294a60f4b7ca5f94bb10fe1f2ca3b80cd201240949838864a9574b7ca5f94bb10fe21bc7a487cb28ee03343ca863d295640248128865260f4c1c43352dfa97621fc3e592df10ce4c1c43250cda83e21e2857ce710b5e219c85792e125ae21daa55c86f097252ac87b85baa97f52eca5f54ab897612f4a5994ab108952fe43f94bf10cd467eada8293233d52ee77d88672976143c8668f350f2a5364a438feb09e616bc2dd88770322354c90593791cee464c80493ad1cf21c5c2698ff92b7e10240b78d4510ca443c07487b92aca3b728c9d2df203e2192a5dd0cd1e6a219ca3b82d1290e52ec43b4e77a71e0a6c69850cd8a1e434282bcda510de43dc2df8d970c563ad4762cec50c593cd677d88671e6a1e543e59057219a143c3ea87d90f8239dc9bb4f3590ce1e5482b90cd0a1e3cd43ea94d9290e21dc8c985792b621f0418394bb0a9246741688f2d1c16341cada8e752512406c4408e2910da38e41a69242ab631f2c3ec95c9220e56c48a7886ca19b143c868d52f0a89415e79a87d50f2a3be475590e920f251e482b886729b2143c2dc8cf90f8246742f190491a0e434441f505784d221dca4388669e6b3bec79a88669cef13cc31e94d90a1e1f042a285491cee21e48a385b919f216f47fd905710d93cd679a948710ee4334279863d29b2143c907886f203e21942a4919d1cee1d348a4921902561724a44886ca19b219c3ca90cd0a1e483c437948710ee507c43c91930af2103c20988651bd234246dc863d0f8252ec89f4db98f2a521c43b941f10f2143c8c985790806138c3e08549221e46746dc868323154b6671e87cb0fae1f64883923b25b234ec79995b51102203479f4f359e6a219a89fc2d11e1a44fcada4de9a04a56ba79ac50f1e6956be9098d5c9e6b43347f5948710ee507c43c8f8929b23be4874886f0faa1e548c985791cd2103c43292131e6a3424a5d8cf928c256ba7e1d1071a763f0a909c2870136489a6aec0591ab93cd68128d5da55a3572866c86704d2521c43b520f8a1e1e549459193a326152281fd1252b6946be7039262a3271f548b187c09e7f3cfc43654a790ce53649ac886b10ee529c8c9825b216e570c1f88f2f244a146c27491af207e402478a8879241e433285bc87729b239a4031805910f221943c9868b07d618fc85b90e324063cd49098de90e363652a53c877294e219c1f8917eab9b48644749062ab931f64ae455cb87e245faae4c7cb24f1571e8929080ab8b162c2dc55c38a2e0fb42a24e099c1238a2ae0cde52b8156f687b886eaa6f1a34a9b8e190f794d6643f87cb10ce4b8443b93592b4e51dcade55c19b2e3892adfc83b108a3c7c1dc535990fe1f2c3c9887926b21ffaaded31905a24a8c82555bba71e0ed441d55b98fce161c71255b7865220faadac29710f21e4c88f55b3a4f235348cb55b1831a064443686051d5556be7868880a5a70b4416b904521124b4c4404ce399c640a2ad6c50f2a8956ae66880bca09b0fa4432805920aa02f2907d20f20993bce86883b8a1e343c477955a9a08a1ee2ad3d0450f715696a5682d2ab47173c83955a1845a21e4822957cab3f116c9494f538f8e3d4aacecdbf23154ad628d80eb256a2192acdd04505a156665499100ab2f299472e53a5902e20f266fccdf24dd55963cb9565060a4e92ab2ce27063a5592acac31f072e0ee2ac9c3f10a89540e18f9502a2f7097c8bd559190e2062c9f551b19aaa49f2897d12f1ca6448e89191b0a8ab21ac31e928b0c12515286ec68d21ba1ee2ac7d3472805444e1c78e22aa533d94a944e499c92444a798d2371e6221da6b1cd6310f156362fa8e30a6eb3fec40590bea037406c9ba52c590f21a343dc4d3b9a7621faa84d4030f81)) (q (ReplayFast.packedGroup 6 0x29e45478ee715da47948ef94a1171e47045d38ef119863f2c9b091be99db219467690b305a63c3495682bd222249baad7c0592b5d52ee951952f21c544b67f18880a7d3162c9f44efba54654bc9125285a50a3d3c0668ef8a50b4a149ac53a990262112942c867250a3be49d48efb225a52ec9c787130e2e21e485588650a2e407aa5dd4bb285221ac41d906921ba21e415383292b7d437686e912ca7533bec4338f0110ca53642da85af2752021403e85190a3636ac942863d20f252ec4358ef9225a362ca3188771f62400443790f72a6e21ac432805910ce53642d7851b271e1c4c6b193c310f1400631e907920021814a3c858f110221b40c78e9d1e063e546aa931f1e224da48894d8b9df6219c780886529b216d42d793a9010a01f4a5d886b00b2146c942863d20f23be48968d8b10f2456c4378f8728c621dc9e1883b0f2e45229e1c86503be016443394d90b5e146c2da871727824f0c8848d9704be21b4ab89219031e0d5401f86e11eb635b488b9039060a40728adc63d20f2400430294790bc6163c2c6886d1082063c8ad8f171a5e54f29d4d4bb10d64a1489693a9294e52ec43580590a32146c6d588670c7a41e477c8efb225a551c7d8905710de43dca9bd5370f0e459c8d1553790de0164422912521ca3c6c7218e292a6e386443c87bd054e0ca46875057a0f21814a3c85e30b1e21b4422818f0f261e1c43c9431284a151aaa3c51b1b56219ca6c863d20f23bec8968d8b108221e42f19425244a55c42a386d70d9e365c746954720ad4a1689684f310cd3bee77d928510cd572e07380f11c4d4a1694295cb10ee44b4279863d20f23df4a6c94bb10d634d443787cb10fe1f6491b8f3320ee57246a683071e36408c9d1834d06aa22047e1907d203e4a5c872946510ca420c8929183255a078ca99921d054221e29d1d4d910d621b48c48477296a498c9d19343228e4b12a5ac59d0b7a15229d1c5b9231b150c93150239a9a34d443794bb10d61f2c43f95cb10ee0c1c78d912d09e618f483c94d90fae1f64784886520462204309886d06aa3f0c83e918d19f24a5ca3294f7012a420c9568879274652d28c6d021231a05ba7e1c51b2296468c3e05023a9b248947848865007e21ac02c9219069a0d2c43685c91c2e152471f851b255a468ca1192c4a0ef1f2c134887eab9744b434995caa50b219ca5d886b1a6a21bc3e5887f0fae1f543ec912d29b213cc7be863d250a063ca3e8191039221b443b9077110209a4a9a90231f8637bc36792f30b7243d480f917321ee1e1c432915b1c4a204c41f94fd1f623c6a979d12d297634d4437851b25e646849624defa97621ac89687d70f9621fc69a84f30c7a41dc307826929b245bc7849219244a385c43290571c7e1c0c01f8e7d0b724ab43a9851b1bde56d4826502390d60c1c8c88f1b10ca42448be8797204534d669a8866a8ef141c67c4ccfa24a412269ac7cb10fe1f648968d3509e618f4302947910da063c91b887728c71a4c81f512d9df64d64896946310ce536466794bb10d651dc13488772b86219496f8f9b215216d42c7958710da3aaca3c9079254654bc871854721a21464a5c90b7207e3ebc8228e2d1e1a4e240479292999f518c1348877225a1f54868952f0a0e333cada9399105220549088e090f89333ea31912d25be561c4368eab28f241e443392a329b254bc91284e904d221dc2a395c310ca1f54a5c94bb10d642dc81f8faf208a38b47869389199e4b2c91052dfa8c6219c1348877288a40faa40cf33069a4414a408f3ea973518c134886710ee44b4440860b1d56511481f5463a8c61e4c43c8297283e0b4443b9045207e219aa31d46328ee0b4482287b8a8c744b43ea87d728c621b42c18867290656d440a88172971520ea5482d0a8c71f2c3ea87d9225a441ca3194a905a256d44078881069a44943ea886729b2520c7558ef920f2178c87485b90a0e41243e054a9a08a1ee2a31d12d28c61ee43e094a9208a21dc16883072b6a44944078881069a412471c9402a25b3bec896879310f20a5ca5d886b00c621bc96f92a31d124a8c12d826510ce420ca6c922709d254bc91252dfa5be21dc4339473207f0fc48bf52dfa25a1e4ca0f8878a25b3bec89655cdab9a219a896d12d0f9621fca5d886b10de4b7c2d388670a2e219481f82692546096ca9794a7244a13a4909503fa5be145c43285072976219c89687cb10fe1f5481f8877294e51cc1f8807d010a151c3e28e0b229638a44408e1919da447c890503fa97621ac96f886f225a1f2c43f941f10f240fc3e08305060e1ee48a58f1b208a47cc4408f0d2b6a52fcae3503f90de44b43ec87d50f964b7ca0f8879207e21b4a5d886b0a2e219402c88670b3a169c28d87d725b248ecae492fd110233b4a9a8d5d255a4f7c2748f9b0392466c9208f1b064a556c41f803f25e24e7c831503f8a0e21fc3e087b922963f9c8f9903f29913bf61c883b8a5e74bcc43552fd90da3ccc30992fd220a11648568efd2a46447c16b521380b2484c95652dfa25a1f2c43f87d525be21b486895a721ea1f041688e192b694b7e437912d25be16b43e5887f0fb241f40c68e5921a23cdc3dc919f2b354b7e89687cb10fe1f543ec886f21a24b7c43690f5214e41e475581bf279e465a853c86729b244b43ea92df10da43d42dc8f2f10ee) (ReplayFast.packedGroup 6 0x4ce490d8da79a564ee2addc867250a21a427495bb2516369ca2a8e6907fe38742b2937b285a389a8d2c7fd10755236433928510d213a495994790c0a21b40c684451df60e2aad6c6d108ca41ca992c8670a364c9443580eb10ca0fa42a253258a36219c942886909d24c9443280e901ea03acad685450a920fc41f783e310ee0c14713863d291a1864add879507fe47d43e0548da50a21a443384e90c7a36dc72288810f2a46746b6928b1b4e1f046df83ff291a469470594550f66159471787b4ab5b4c9443280eb250a21a428d8fdf10f24344433925d0a8933ae0c89278a8d712d4831946b24494c96433928510d213a4992840908860fa4a238f4b20c651ae6e6946a9bab418c9128dd528d7377ca35520d90d63b44209920d10f156ee43587951da1335e8ef8cd7164e357c87f4f259e364362834c78f24193a7614a8878aa070a14a81553d9c2e54f283ec8790e4248aa88cc8690e3e111c9154e5590ce13a472a536990da47f473352b3a50a21a495984e910cd4ace959863ca6db4db4437508fa0f242244408613211e182c9b4911920514ace959907d1d3a21dc13487d9066e408c43c928510d24acc834871720fa3c94add8e9d10ee08b4a6d93df05b207343e090790fb20cdc8118879067e0cf445e884d1c3222048b3908910da05241a68e671e22500c1978d5519d656b486c4e9da88a1ee2959d28510d24acc74e9125212a1c7c385861310da182c84783370f2a21ac3cb90790fb2408c43c928510d20cfc19e886726560d941b1835524a24974886946510ca388ca2384431c6e4d8c831532b90ce182c437861310da423c19b879510d61e3c3c390790fb2408c43c928510d20cfc19e88bd26564104a18924b204243ec43290611aa249742a34e9da566182c437861310da423c19b879510d61e3c3c390790fb2408c43c928510d20cfc19e88bd1d3a40a48728cc524a23c6c087810526564104a1880fd1ab63a6c87d8ce5206a4bd4a1093490b52219482c90c2a56741f419b879510d61e1c3cb90790fb2408c43c928510d20cfc19e88bd1102459c436834d2566425489290111e2242240a488671cce3c5c81091b0a567220445e83370f0e459c436834d20fa1e54435878f0f2e41e43ec9023250a21a419f833d271e1c7c3858867249621948a68877288a40fa925c86708860fa4831924b256554ce6b79092a0fb41f477c537f857a4dfa83ed28510d213a443350d9a1b221aa7e1d0450f754436435805f22194c8e434840b26454e8e1f8916a9a6f21a46e28dc9087a516a8c7c71f231d4dfe15c937ea1f7219c27492a32a5e3bec839844721f555ae83c956a9ad335a469b8e269d37389c6a88e9b0c2618f2a8bc495096a3e749115023a50a53c44345077a50a3e24434542d8ab250b29f9cb9327e5399e733886ca0c31e5c3ca879310d621e48d1cf1b00be49f28b3d28510d2219c836860510de184430784e922ce54bc8d19061039a41dc222916f22f238a487a8e430a36143c69a922b24e639a46bc946723161eac3e04d3590d60fc443b83e910ca4e3c390914d10f20c9c8be925ca0ef22049428869234641840e6886720da1814437916707d221941f88877007e184430784e907c654bca52907710f249741169499060a0c1c3e087b922fa36fc7f78d35271e408c38b8f26a0472194040850f1ada408499c4d3590d211148a25077a50a21a483686110c1e13a43908869088a48ac87586830f7152963cb87950f265292830d28510d2219c8b383f110ee13a4a97888120c241dc69a822d22bf457cad35077a50a21a4433906d1102181443791672a5e41841f8887727be0fa4432803f0c22183c83b90230a924eec3cb87950f2621ac43c8f1724ba3e1c0ef93d9060a545a811d3431e761f5441d507787d221941f1851b01d652f44358d6d26863fbc34387b89a6b54bc1f8887727be0fa443282d305a2422c69a93431e761f5441d4d3587e221dc1f488650a9252f42d48d0b284a21e43c993ba9efb0fc443b8869245649cc6858d79284a462c3418878a0c321a48b383f110ee4f7c836860510de184430783e910ca13a422294df24e645bc8bc8e691af243d4714918b0a36143c72187ab0f764b6c3e090450d0e410c43c87971d6e4f840ef9060a3473e6c43351798a3245e28b3d0570a8945ee182917aa0af146497855478a264bc2a53c2b905a53c5e02f886509d24f5280ec7d92b75445e274844524e535b63ca8ed09eb721fc370904aa2b74a144384de19bb2378491151138b0621b40d68ea2a63f37646f092189d3b41e4309860b268a21b292cc58d24b14f0e28d923e9c0b381471455378f2e1ee2800c7d110114ca699493e0a8c70fa401f8864a2cb141c8b2543782a250da6c5c6050c793c1644085850b0e3fec78255bfa1d216ea86ec7d91c2216ba888d2c321413c360869240a37f38442da5277845a42f292ec3e907e2219443b803f1cfd4d8654790ff14f549461a99250a7e321b49f89544aa975234aa550cfa19e4d8492e4f479e8e49da9c9d38f054e4e4a8b0d12522c220fa9b8d3890a8d3a86799858d0b063a849b8536183ce21daa13c8670dbe509aab5d4791e21478e8f291e315fe47ac86a956a9fef4e247fb4cc383c6435a8e0ce6315ea3eec7e38edb15263b945788fb91f9a393c7e28f811c8e47145c991c91da6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2204948924f0692538a6afcd5f10f136061f4955ca5d34ba443f4eeb90da0d4c7754f0d90d601347864d8390ce0fa428b8544aae755cc8784d6590e206b40c5923ca74b463c9d290ac9cab11149f4557dab423bc47378fcb23c247ac8ec8a87150a045408390b8a6473d3c066944710d154e6a9c8fac99ab370c6e088672926489266cccd919a95466a8c939caad33d2c7fe95689e2f3f2c76393e5164d425e4339285212d33066f88df51ec53e267348409247d46ee4f0934b13bd553e3e4871f10753b7e3858ede9abf017c71651bd9d9a3b545328a79151e46f499e90ff1abe21ba8e6cfcd239a2c948f2933d2a9d39be5c88b89174a39ba880d06b1d9a3b545328a79152a440457a8fbb1dd22bc47dc91cb238e3b9c57691e5239a335c8dd4d3390f20a3c11681db1a6556865d18ba128a62e2283bc86924e61c44725525990363eb2666c68d1999432619190c8a2af21bc6cc945b0e1638926ccc86f1b32455c7369258a9374a14a4d5135856244d2690c86d028e3484a8e4e4b90d23894382945aa9a71f641d594d2a3bb3f2c8ee8e4aa91b219ca469076a64b21e41169324a91b219ca468881250a21a4274818b2ada21b2ad2c2912b4955ee305957aa493174c90c52a79b76381c953509f90ca21e434187930cc6427c9248e69224e4852a49c43d29255236942886910ce52347cd906d0316183c436548da50a21a443384e9291a3be40e4818b10da4a34a528eb910c94a363dc8dbf0f8154461f89510a91b4a14434948d10ce13a443f928d25461b8c37088772b423e244368cc1271e0b440e58ef89983219c942886910d613a466088791e2e4ad477c81cb03925504a3387cb1075330643386e310ee56846609322a187355c8615323a50a219c43484e92646219436d86e10da64a8cabe8ef90c7a1e4c0e581c9240e0b448a283b7087a11ec811883f1c4a1f1c40992f099834a144338e6929bd3e26433928510d2062c7c4528da50a21a4a46886b10ce13a4a23886501d64a34660870b0e3e1c8443c805f1caa21b40c58f889cab219c942886909d2395470b83f11ce25442946c867250a21a4274928d10da184431e528d90ce4a1443484e903164a346d2844524313306433928510d233040c58f889983219c942886909d221b431e886719820fc443b946310fe35946c18d81250a21a4274944710ca523443590790c0a184c7cd81c9294a49ac8b087b90f823ccc88a91452b1e422c21e955b25da4d048c24d65a50a219c43484e9231611149124cc1a50a21a443384e9088a4892a46c867250a21a42748ef9031621b4433928510d213a431e887f0a1e1f2c8184d8b90ce4a1443484e91b154fe69fc886ea64b21e414a92c69bff370c6ff52759fde49d44425119a2324a7a8ced19d264a143c4355325a33a4c94433928510d213a49598ef9088a18f477d948d10de33046b29063244a377c94f8e690ad650b477188790b5635da771d07910ce4a1443484e92566111477d81911f0e3b8c8cb8d4d1e4a0c1c43b944522fd3c969f08f250f2e4c2419481cd27b64eea771d05906da21dc18391890a8e21b48168ee31ee950b68ce928510ce21a42748cc125664c9477c84451aca418c9128ddf253e15ac734948d10de3bec0c8863d19d60e2c82c87fd10ee56846bb887927b250b428b8864a85b21dc8618d5727c23c948308329039a4f7c41d4d77a0c621a47fe8f0f1b2637d46bb4d65a91a21bc433928510d213a499284451df618f48ce88e110ca359492e942d10f1359643383f110ee518c4348305060e4184a2a87c129521ee46dd9145271e1c849638879114650940ef95bb1f413306a46886f10ce4a1443484e925664c9477c84451df618f48ce8dc51b8638ec38f911924e639a42b58d791b4235dc1f888e107de50b443b8865253621e4a31841927b208b40ef925d19823e84938830522fa129c65d8f8b0282414c05080a52b0135de6d08d790322219c83192251cd63e74675919710ee35341838f1b22fe151c95b8d891b6e35dc3cb945511095236433928510d213a431e907925664c9477c84451df606448ce94790c0a3644a46905910ee568418283071aca489436d931a9acb219c942886909d23be40c892b3088a3bec31e8d9120b221dcad08607233a23841f783e310ca35949158f4b271e1c847fa92c70f2e51526b2d19d11c2219443392b3250a21a499284e91df211140c88efb0c7a364482c887728c6523418383050c0a21b4305888128f241e4734942d10f250940ef908b24e23594713814719e2399a98dc867250a21a42749063244a1b4ca2d929f0e164f6c734856b1c4a4c6c8068d612b3d547e148828511024224a8f8e22a12b3fbc8c59275a4ea15e28cec545233a50b6433928510d21114274872124563ff41f18867250a21a4274879325b618f43dc8dbb1b421a0c875519da33a21ac4339325250a21a4222854507e221dca3183e910ca54bc274887924ba08b40ef805f26724f641828fa10a923a3431e95bb222e48ac6d08d79231651543cb927d2aab375caaa9012a8ab1f046df87b8ab774e3c38b82d92436369e68b8da6a33b219c992928510d211142a283f110ee518c1f4886507c60fbca9784e92a6221e492e822d03be0c141838fa1233a15243ca863d1d1a1f046df9145271e1c5c16c958b1a2e1a7471795bb00be) (ReplayFast.packedGroup 6 0x22048b78fe70a2e2194287851b28fa21dc3eb83b7289a49f40dd810919ea4124927886f24de0d2c69192ad28b54cd63c387c0a17b20fca3e8877217a4cd47a781c7019a496c91590a31cd24902815cf850f0e20fc951932f0f9621fca3e8877230649b40c7886d03221f54433931b0fb2525c8c887c0a66b42f41dc8f4f019a0ca491588790cde1ef28c8c867229e21bc2dc95010212162443f9171110254d4aac8fb123222192a4bd32f0f9621fc0c7886d10ce4c6c0c8914f10de1e1c3ea81a9110245c43e0526d8f0e21ac287928b1c3a1f02676d32f105238643e053f79e3604849fb4f85a65e20a43e5887f0322219c98d818f10da45bc3ea87d71f0a33b470c87c099db21b48568f3b1c5233b4a6294b524d933b670387c0a94f529c6764f85a65e20a43ea87cb10fe0644433931b031e21b48b788131c5221b479d92f10a921f048d7c4770b3a46ba997c867265e4c6e222931aa65f4cbc7c253599cd20164670c8690e2e535a7c2cf8519c24d640c888672736143c435818f10da16d42c194970b12146428d8f0110ca4cd4a8094fd205606ec440805f1eba42447fd8879076e54ec3de532fa6b251f443b82690322219c78088652736143c4358f851f6233840c7886d0b6a160c4378f1b1c864e749978e6900b2047c02f886910f24f7c78794df24564e84885532fa6b20644433939b0a1e3e140c7886d266a16d42c1886f1e022194a3e887710d63ec478d8e431dc609a4670932f0a32457c79083b306520edca9a88792a765414440515fa6b20644433939b0a1e3e140c7886d0b6a160c4378f0110ca51f443b886b1f623c6c721939d266a3b8c670910902424c948af8f0f108a21a4a4e915d0e364e0a8afce190f813e169ac819110ce4e6c287886b031e21b42da8583292e146c78088651a0a3e14815d24103765402682c05900be21a4a7888789f0b4d64a3e88770322219c9cd850f10d6063c43685b50b0621bc9948f85212e3384a4b85191e02219499a910904d234140dd902b22be22047fd904f20ae4b6c92e88789a0b3d74885883b03264e3c9ef9226a2bf143c435851b10ca21dc090915f1a0a34cca7895aea2bf048443b8cd110ca42248af84eb278221a441d879322913e4e4328877007649c465d8f929f0b4d64a3e88770322219c9cd850f10d6063c43685b50b0621bca4b9109266a3c044328ce11f0a44640dd9501265240ac28d811f19a20484a3185191cf60dbc133825f2092388c3dd92db1ea139ee73f88790f2620ec68387b8a6530c141838f1aa233143c435858310de219c88c921925463d7441d8dd127be38f4ad7d5af10d13d763cb87931eb937464218dd1107544662c1886f0a3216fc232863d223243f43cb81a911023fec3e04f85a6b206440c7886d0b6a418c2e0854699c34d640c888672736143c435818f10da16d42c194971e02219499a81bd038e54048158ce11f0a4ca288cc50f10d6466c95891189ba337346e84f85a6b20644433939b0a1e21bc78088650a36071c786932f28fa0d9c1b7836b0a1e21ac082851b10ee033406988691f0a3c6c721953521c24e74440887910163c3a7c2cfb103ca53c47c253298a32412428787c125b61e5c7aecf5d10f14cbe9ac819110ce4cbc9cdd4d5263616ba997d3590322063c4368867265e160c4378f4906ee0dc41be8f0110ca4cd4a3e88770a36143c28c886b292e41243e087970f264e6c43c8e4300be4ca2997cf6728ba4c6ea6c8868a6b34d644334ee38f0e3b8a9acd35910d24c6c43f92e110ee412c99792a327be39ec436818b23de53549f3844510d6146c283851910ca16d49d492b9110256a43cb8793229a21e41478f4d00be077c844913128c64f72ad4c87f0da61b6c82e847d27b94ea63c38e15108a550470c92db10f139ee98d935910d221fc970887720964a8c9ef86d30db64e0473d94d522124e747128787275139ee9ac8869088a21fc98d904b20ca4d6443492e110ee4a8c9ef93811cf616ec9ce87871c2a2114aa08e1925b621e273dc59f0b8615229acd3592637033498d886b10d247bc434931b10d61e540de8f4f10fe4b8443b818b1cf621b482590652882351ca2c91e327024a8c36d88652b522204792953110f23d5475981df05b2422ca84870b231e38948318e3728c63dccab18fb321ae210c0b18e1f242a3c8c7348d6caa1354c443c8f5510d249cc915945b10764d2c8a1918306463e44a844f2588f6524ca0b870b27514c6e43f904b019a21a436d94ff20ca351c0e381bd1e9e4b8443b84452636062c0b3815d02ca21b49c08f250b76512c9ce88650f0e4eec390918f10f2418c02f9424a77721a4939945b27764d2c8c190289e4b21a46a48f252b7239a489291830e16519c41f531b819a21a422294ff038e06f47a7949729aa16d48bc851b0a0e35248248e6928ce1f0282ed273108a366c82e4f2590d240acadc934b0e1649ca6bbd2a320953b8e3c78e28a6c33ee48e98aff15da43549b08ee6a85b048494a52ed9c2216caa4ed49d010a4ab4841828d244d556e1f4854aa3c721fc3f09064a3cf3b4c8f391e2aaff0fa4abf92f0a173022c6c18864aafb56845cc933d1cc63b6457a91b323b647a443b957d1cde43fc85c8e5713c202944ef558fa1ae42228b0c87906524b1a8afc2d31e9a457a859d0b31c45568ead18546a9c7)) (q (ReplayFast.packedGroup 6 0x52ec3c9949d22e739a402c902ea93b52ec3c990cd107e3e1499788672636486427587cb10fe063c4368191229e21bc89690e307d221947a7949d265e1f5c43387cb10fe063c436819122e638f4712931b229e21bc3ea90f5292e33247a18f6aa9774cbc433931b0f9621fc0c8818f10da44b47c290e307d2219490c8f4f219a51f443b87d50fae21e402d81df297609a4a0f84eb2012489c0429267229e45cc4379083013a43d471e87871c4a204c3dc90450e82497c90d5267a65e219c7c2931b21c60fa4432912d0f9621fc0c794bb24323d3c43c805b28fa21dc134941f09d64024042807d244e077ca3190cd0a1e16742a1886b24c6499c9c68f711e6634bc82291511f46388c8b087971a2e534441f54bb90f20a5c896cf85265e219c98d92190f9621fc0c7886d10d213ac691912d10f252ec9a18548a25b4cbc3e5887f031e21b4433931b1f0a486443484eb1a4644b4a3e887704d23d3c86687d50f263f3c168916d21ea4644ad2c813107d3f3e99788691f0a219c98d921909d6348c7f6912d0f9621fca3e887704d23d3c0c7886d03221f543eb8fcf0f2622048b8880d295e45b4ad290a09f9f4cbc3e5887f031e21b4433931b03223e1490c886909d6348c8a787930b721624896947d10ee09a487183e910ca43343ea87d92a6a43d472288132b9620fc1db8fcf1cc1348e99787cb10fe51f443b82691f0a219c98d92191e9e438c1f49463219a06440c7886d22de1f5428d850f0b3a150c435926324ce4e34799913b11023dc4822904305a20b4c691924f10f21e4c96d9049224a0ec441f524f90ca077c02f828f247744c4711512da65e21a43e5887f0322063c43687d50fae3f04896878721e944b699787cb10fe063c436819110ce4c6c2dc858922e6453ca3e88771f0a486443484eb04d2438c1f488651e9e518c86687d70fb252ec43c912d24763ccc927916d24f63ffc16882d31aae078c0f28cdb107e398488888809cc321bca7e8f1b1fd9336e6918d571e6638f499787cb10fe3e14433931b0322063c436916f0faa20b466d82af1cc23ac415f92550c9e33b4714524f9f0a4cbc433931b243213aca5d88790f9621fc0c7886d0322453c437947d10ee09a4866916f0faa45c47f388810352464441f91251c32493c71482bf2aad464699787cb10fe063c4368867263606448a7886f0faa45c444081a928fa21dc3ec839123223fb2896d32f0f9621fc0c7886d10ce4c6c0c8914f10de16e4866916f0faa0dac3e091711fce44b4440883f035250baa5dd32f0f9621fc433931b032216e4a3e887704d23e1487192191e9e433492e822d06d60b4414a883f0f8244b6892932f0f9621fc0c888672636063c436916f0faa45c48969048a19b3e1499787cb10fe51f443b818f10da1f5c433931b219a21a4385918f1c2e52ec7a793dea19b4cbc4198f850f9621fca3e8877031e21b43eb8867263609a406690cd08b23e0a866d38f24321d24a414f8388ca42b47c187072199349e69388669f0b4cbc9518f851066562c43480cd1a0e1ee2ac5d32f1f0a20dc4158833271e4a8c3e5887f28fa21dc0c7886d03221f543eb88672636439c38593df0e2e463c79c88791e9e071c1f183ef24ba08b418287c128aa0b643dc91712b16220434f82bf1d7a1bac6ee902b1a6a21bc2c1914f0a865312815c50f1faa40ac2dc8e1d296a15e425b8e311fdd375e8b888809e73219c9ef918f1e7149b628b955a9f0b3e1499787d50f9621fc0c7886d24da0644433931b22de40ac4358e291c863cec951947d10ee1f5c3ec92f12afe43d4a31847d08ee219428d859d24c64e349338f331bba381c89d923b060e1f048308f7125b61e5c437904510f2516c145933900be077c9568fa124fe375c68b8d669f0b4cbc3ea87cb10fe063c436926d10ce40ac4358f3b1f0a51f443b91af107e1e5c3c992f12afe43d423b88650b3a498c96390451ee146be99787d50f9621fc0c7886d24da0644433931b22de51f443b87d9230646bc1dc533588c2117487551af90da40ac4358e291e764bc487a91af28bd40ae28790f4a17b21ac41f83b9065221e43de90450d1a42f27afc32910f221fca3e8877031e21b40c8913b037a54ec3de91711c3a2204a9a81a921be3d7c934526da65e1f2c43f947d10ee3e143c3883f23063914951818f10da06443ea886726361f64936902b0a36143c28b859d10ca3ec499a91710f4a1e8c70d88812a6a389c7db9397076e0a6c14a82911c8e1d3c36793592145391e5e18b9915ca29c443690d520d62a7c7458af51f8a2bf47dd91cf107e21dc43f88651f624f8c5498ee515e23ee48e58e4713a2219c86d8ecd19d232fc76b8a6514f2473472791e9175e45c4878888122de4c4464587b913f221a49f18a9f14e241146368e4d1a164514960927c9c9b30cc8358e8b15ea3eec5498ee515e23ee48e589d11d9a32fc76b8a6514f247347278a8f1dce2bb48f28cd71c9a4fcc5dd91d51e9e425ca428b571a5a4404a508ec71ca22e3c89753979f0a1e1c41f92a3265e1f2c43f947d10ee460c936902b266a145c4328fb11c8a1f640c888672636063c43687d522e22204a9a8e270f461e942ce850f0a360ee419488790f7254ec7a7953b019a4e5ca9d81c7019a49048a292c182124b02851d32f0f9621fc0c888672636063c43687d522e2) (ReplayFast.packedGroup 6 0x3ddc4378f4903b13dde7c281d91bce1c7c385913b1eee21b42c18fab1b924bbc4334fab9eee21b42c18f492276379c38f870b1f563f4c2dd88152a313dde7a4913b1f0a379c38f870b23fa3ddc9fa8fab1b3238929fac88123321f7c404546da8da03349fa879310f250f443353f5a8da03349518de727ea4f6c82287b8a7eb1f2c7c2946d019a4fd44379285108a48bc407881523fa44ec4408fe32a32151480285baa8db1f2c7c292851bce2024a368f4f097a12e49fa886f245e5334422880f102a1f044408e071fc64e742dd54cd8f963e146f384bd25ba3d3c942922f27ea21bc25884b90f0e1e3ca6694511d2e20bc9b3546da8da536443c546d8f96412c6f394f10f26033414d953b0f7153663e5904b10ce5364912946d2a5e49726f3c869019a21a43e58de71f0a4a149fa886f245e44eca1d88452742203c8fe88811fc654642dd94d910cd50ee43487cb250a3e146f3922f22764fd4437879528761e4c3c3878f10d621e46889451054e20bc7ac92d10b064f1aa28d13b0f962104a2893b511023f8c9674de79bce21a43e58f85019a3c549c79285246253ac7ac886b0a1e16c473893b2a9d721a43e580cd1bce3c549c787951eb221aa6f3c8691f0a03349fa886f271e4a142c5858310da379ca75870f0e3621e4918922f227647f40d6911b0f0e1e3c968511b90d24be488d93871a31379e9c787030e0e379c6f58ded10f221bc434858310da162c0668f85250a48bc89d81ad25024f2484d91691dc641a488d8e6900c641faa75c0cd1f0a4fd4437858310da163471287cb1f0a4a14917913b23fa06b48cc94eb11014fd694293f49e2b21a43e580cd299a1ee478a8d0710ee4a8c134904aa88721ac20494431da1349e0a285b49b5716bc6d585b4a6eb14a49ba8f3aa25b15142d49188a977460c1dc4f85a65e1f2c43f947d10ee063c43681910faa1f5c433931b0fb23e14a5d8465225a453c2dc886f0b12349c2e385c10b7e2194782934f219a20d41c894fd2b4a43d46fd8ebeab4b21bc43f8fb11e3609a4a9a50cda65e1f2c43f818f10da52ec433912d0faa1f5c85690cd2b4a43d2896d32f10ce1f2c43f818f10da1f5ca5d90ad1c7e43340c8931b28fa21dc3ea851b0a1e145c4358865225a09a4741928500b20334a0f88790f2645b441f94af26a2220487e81410286569ca53516d84d2219414d82d122da45c4440953f255a56ac7d392f69d074cbc3ec88670fae1f543e5887f28fa21dc866818f10da52ec23290ad0a36143c2ce851710ca44b4134886b03224c6c8b788691d0633248c28df5269637cc239922b1cd23d7c41a8fb10f8245c444081a9072254d485d4f5f90d6569441f8e290f2e519c72193f724f937ce99788670f9621fc0c7886d0fae52ec85690cd1be6569482b4df39f0a4cbc433931b0f9621fc0c7886d244a415c9978835230a21a4256886709ce3d3c3e5887f031e21b43eb94bb215a126c6f9846526963d146fa87d926361f54a3e8877219a143c2ce851710ca44b47418cc904d221ac7af805f10f243cc95d91f30f4a0ec492d909d28013d7e9978835212e3d3c43387cb10fe063c43687d7297642b48c28df310d211949a58df50fb24c6c3ea947d10ee0644866850f0b3a145c432912d0a363a0c664826910d63d7c0dd8dd724fa0ebc94a4dd790fe4fdc0888dd6a30b3a0c434932f0fb2219c3eb87d50f9621fca3e8877219a063c43694bb215a146c287851710ca44b4134886b08ba11840c8931b24e649848c28f4f212e11cc27392d7106a20b497890ef1ebe42f493e932527ee199c6ebd5351bae496a85ed32f105a20d4435886726361f6419483b7075e21e485e84010f461e944424f5fa65e20b441a87d910ce1f543e5887f28fa21dc287851710ca09a4435931b21fa51341db8f5ea5af4cbc43387d70f9621fc866818f10da52ec85690572b4b1e1cad24cc990d221ac28d8867215a11946c5945b1cda3d3c2399261230a332496b92f10f0e3b3a664d0fd032a490296bcf4f102e21fc134851b25e243bc301861d110254d49fb92b706520edc43c92d7057e3322877cf4f022243bc95b83b705a13a0e434932f10ce1f5c3ea87cb10fe43340c7886d29761194856859d08ba118498d886f20b63a0ca2d861b102e39b423984e724c235ec97888850f0e38747108f1d0f7944b6997886726361f2c43f818f10da1f5ca5d90ad08ca43347c2947d10ee44b4433850f10d6145c43293590a3621a4275948b24e6516ca318df51e8a09a443787531cfa1a34182830710f24f8483095b6a25b4cbc433850f10d6145c432931b26b2146c3e5887f031e21b43eb94bb215a38fc8668f8528fa21dc896922528c6333443c81df2a2244c404292ad04be348c8a48e852952220414b90892a59452643287972291348e41a829b29524582896c51710ca143c435847320ae1e1c409883f199a21e419482a72952405aa5dd4bb225a3334691512da65e1f2c43f947d10ee09a4433931b1f0a44b4a5d879324323d3c8718ced223e520a676d32f0f9621fc0c7886d0faa33b487a50e3a65e1f2c43f818f10da52ec3c987d50d1a438c87a8e190f79438ea5d8f85265e219c98d921909d61f2c43f818f10da06448a7886f21c60fa4432912d0f2645cc7a790cd107e527404e829b244d52767c28867263644b487183e910ca))) (q (q (ReplayFast.packedGroup 6 0x340c8238ec31ef24a8c942886910ee4f7c4368e91273a390c83087c1107646948a587d928f5418643b851b10da145c432928510d21e4c830903310f24f6418387d90676534c4208867212e41b498d92730bd616d487b902926da4e1436d8dac9ef3219ca22903e9d87340c66f81cd1d861e1c7bc8877288a1ee27bcd28510d209a47484ec39a06073466f904703863b0c43b8f790fb2408c43c8867212e369498d932904d2489492e88669d873b0ca22917e9d870fc44334f799a06073466f9047273a390c28b886503864fdc6d250338f2e41848198f789b4b4a144348867212e41b498d92191b4a09a49ef94df24e64adc2f487970f8220fc8a58dbb224a37d47615047a50a21a482392a31d22459c30990970c793a463c387b90f82411470c8e90a08f4a144348867212e55b48b3931b0f0e48643e0918f1973386441f4d039d1207240e681c30286050466f8d0310fe4a1443492a30a0e1f2c7009543208a32e49ce4e91a7b620fa681cd031e663a4265cd3db1c29340e436887f250a21a428d85170a32141c28787cb1d1e3a244328e012546341482293db10763f4c70a87971dc64ae493e8e431c1e3c1c788810d20c2151c68190331d7632e482090471a4d337e0e181cd19be21fc28c85070f963a247008d472546378c43b918320924b6c43c954110cd337e0e68cdf19a621dc28b886519a20ed43dc904522ad556674f93fd2ab133460e681c319be334c43b8cd10a2e2194283851911020e4494287b90f8241146df8fe7209253241a4886d27ee219c84b8d8b263618f48408dbb216a526c8a24cd3a88a1ee266fccdf19a621dc81f886699a71e1c28d8cd299bf1e1c28d944510ee334e28b939d10ca390c7d8906099a33344a2288770a36145c28388651f62334c7718e4320c1334e8a587c099a3452c3dd553787223ab409081272a6e3c0c43b9045216a33440d18cd319bd50ae951942aaa3306b40d4920aa5db1f6497655bfab7e16e2905d46d10fe482ca8c826910ee3cbc433551990ce21b494288712a3221ac43780cd1f0a549ca36887f2416160c7978cf722b621dc3ec87d50fae539c8058f331e7a40842a2901f0a5a44148aa92691f5a0fbc8a3946310ca11748568f831afa432c041909eaa334a1443880cd1f0a482c43695190faa43d4942887110de160ca93941aaa33482c436886f0b06219c8add31b0b7533de98d914ea8db51b49428870a417482c7c2886f241621b467b952722b61eec947c86d10de160c68d928e99ef0334905518da31a418a794d31b10cd4f16436886f0b06346c9e28f28ab432e3cad055278c0a549a805d22f201648da937d26f19ee05ba8add15b10de546480b93990f260a5c43c5399a73221dc9c7946d1f0a21b42c1901d107e20eca6e9237102e1f543eb8f3310ce3ceca625017aa3251b443f904510de405c06682d104d2524443b5017a08a1a4c34688770a1e21e44358f8528da21b42c1851710ca405c3cb8e5f2a9a00fc433931b2af255c47a784eb215a42ac3eb8f58aa9b145c432806310da146ca11954d0106219c2da87d90fae48dc8568f3324c6150cab85519819a0a6ca8c8eaf2a7621faa8cd5192a7754ec822850f0a2e21ac4329161292221daa8cc87f0f96412aa8bc4af2a2d55eeabd88709fa74494420508d8f0e210aa7dc7171075333e9c7829510753aee23d8866a0eb21bc83a862a9f3321bc7cc8eba9d6b21b443781571d69545e6f69516a49f0a0c92753f7823a4fda82bd0570a894a9e42992a69ac7358c4354ceb99d621fa89ad135110155ae305956a9adb35b443550eda1da21fa964d2c910fd51ae257946aa4174a144384eafa5463abc43c954110cd3abe14d91f29c07382c701530fa2c22192a9dc29b2a75455ea9d9160a0173ccc803528f8a324e7470393fea78b382c9e24d4f90ce524481f4fab8e9a1ee2acbd0d52b2d570689d860b2479563eac782d8a5f752648444d459cd221e411691430812351443281df01d24dec713947525f639fa69acfa110ca1c84add92149eef379c39088790e3e1c2c9c7946d1eee3d3c433931b1a6a3d9cae08877045a3eaca7f8d4f1c4934d669a8de71eee219c98d8f4f1f0a1c7c385946d251e486470b886d2016467498d871f247a45048fe8f6522ad4a3e69a8de71eee219c98d80d301963d3c38f870b254653fc7328e2510ee4a3c2dd85870b1a21b4437863d22814a3e6f3886726363e14a36928f1e9218f491e528f8b3e146c38b938f0e4221e411682d90e3e1c2c7128e3710de455c736880f1e964a3c4408e690ad24c3c844886b21b248fc0ed90b9020e0c9c75785251ef534d67c2913b247a3ddc97c8d352096379c38f870b1eee219c98d8f4f1f0a1c8443c92f91a6a53bc71292e110ee44ec9c7946d1a9e482c2dd850f289614642838d4710d621948a687c1199e53ea905d2a310ce4c6ca7792f90b3e482c6a48d970b0e1634734906310de4b8443b887907d249746a3886503be40649bd8d3f27e1353e951887710ce4c6c43c939b1ece35246cb858d1cd2418c43783d110ca077c80c803f1ffe3e8469f8d4f211a45f269acde710ce4c6c7a7872110f21c7c385919d1ece570443b82691f5653fc7128d970b1a418c43783e910ca077c01f908d24ba4bec69a4faba432365c7128de5101157067a78e652b9a57044044f779f0a) (ReplayFast.packedGroup 6 0x4a147c48f4b07d251aa74dd56d1f36337c836907909d24a147c28e9b10de4c6c9158e6924a24e6c8ee8dab0a364ac42b595bd28ce490441d8325075e1f046b491791ff5494627492852ada21b48368f9b24a221fc74d886f263648ac734927325c221dc66f9079028a4ad482594670db61b4c41d934b230640a274dc4e920da3e6c66f931b250a48ac9398e690bce178442285b5256a519a928c4e9250a3e6cab6886d031e4c6c9158e6924e6337c8369079233a4e6c2da851b256215acade85e128ce4904437883b0212043c19283b3075e3bec9288d691d360e2aab6cf9b19be41b483c84e9250a1814ab6886f11023aec9cd945d0a364624a3394192a02042488494df10762114958832921be21e4721939d1c324b6a884cebb20da41e43028f9b10de5174274956d1102337c9cd851b2312519ca0c95010b7e4c6c884870b0e3e1c84712887928b2573483188772a5e3ade994925ca3134a14734918929bd3aee27492851d7639a48c4931b24554626274906d0e4221e402f886508860fa48c44ebb9f36337c75d919d10fe4ad4a338f769d773e6c83684e90c1e337c942919d2096419495a85cb28ce151c23d8ebaa16308b4858828f1d6d35a6440886d02123c6c6b483591e2148a643487152451350643785830c3a3eb2752c86500be572c8988ea51a824652a10c58d0b694a3632287db23fd445e0c79236a62b3d3c92251dda63616d2a8fd0812a3d474e8ce8881035a062c91751b7a54654bc8394e5d9cc639cc76a8e571da639745498ee515ee46dc53d8a8f1dce2bcc8e88fc7238e3b648d991db23b247ac57791d31f9a47145c991c927e6479c8ee91b723b247ac8f0931521aa2bfa748c7951d873ddc41d4f179e660d3477b4cbf997e43fc8ec91eb23c23c5a919d2252466418a83ac1b101964342ad6d5ad10cd434686881d8a9d353a482552d590ce480496a538ba10242228dfc7d9237d382e7a79224a54f0fc488750d199be48ba8bbd38f22ed526e917913b03524fac440937510d9543e4348ff51ffa498426f90ea99bf337ca87949b21a221faa4dc7cb25464344825542b8fb250aaa87d50f10ca07340e48cdf293621ac9538e0b271621dc83a886701d6151401f8ec30c664a144348e9127be152474681c3088a445c9158da11af239a48c5928d0f2e1e3c9a18793258e508443c81df26723e8493f8d252772347c68e8fd6a0eb07240e6949b2a1e337c2a292a7271621dc7618633250a21a474893df0a923a3477687cb0faa1f646c88f3b10ce0fbca6f931b19f216e493990751b3635e494d8eb51d9210629c5c54507e2219a705ccdf0a9241143dc87bb0f0e1e3c7058e292b4e21dc9d18866aa1f337ca878544ab4f569c116938aa54f4a9c4328cdf203e219a953ccdf039a0724953887f250a21a4433909720da3c7c98d8877256648dcab58ee124e648ac6bc9435106a379c2a287b92b3a1f02a1ac87f10ce46749cd52a7a50a21a4a4d886b19be070c0e681c90a923a34433901f20da4a9c4379541273650d48108121075e54dcaa990e4aa834a14434886720da425c41b8835088a3aee3dc928d228950d69538867210a21dc942886920da425c2a48545273650d475d9540a86b412c40494351e66172c9f85541a12e219caa086d310f24674a0892daa54f219c2a283ef212e15246b98e8d254e4e6c8ce904b29864c5a953d28510d220dc41a844524e64a347fa52b3a56654aaadec58f2b794fc6437886d028a4fe49f85411a0ca50447fe8da120624a9a98bc8672a821b6c98b8878a347572c8d15075a5b63ff47fd8da11b36178483a8ec51d695726433931b1df65722770c6110c323b82776d04710cd526e66f85452936337c3ca928510d207342a48eed25163fb4906887920364a8c8688e88a0371e541688ccf0faa458c3e04eed99be15246b9949b0f2a4de49428869038607340e48123024a1ee43e08e8d208a543c4328eed05a20b4c9ed901b0faa333c698924710f20ec46f18291224e21dc01f8ec310ce44c4847939aa0374114942886927b60b4c2a48e0b1b7e1e548b1857908263fbc796887909c234c441f901b28224494426886d20c2420444087cb1cb53bb695190d11d11526e66f879529364a144348eed0a9236dc27787b90d0e219c98d91449bcf36dc2a45047a63616ba859c4bf0f2a3b4266fccdf0a1e21aa75bceb72165337e0e681c919be411c43f8de71c0245fc8b58547208a3a2495193db0a323a3c6818e0f1dc538060e481cd19be411c43f886f0a3623844328e011d1241146f3928525463aec9ed8ec30c66182c304860724e622042f0935b20860b4c168886705623df49dc8f669c0307240e68cdf208e21fc28387cb1c01384e7098e02a62f4a1443390970da64c5a6e7cdcf244951e63d187ab2739411e437904728f23de443b5479aad6219c98d9478aad74a14434826927bd51e6942886910ce41b4a3c909724e6179c420826929cd411e82388671e3e09a443b4f1fa88a40fa823d04710ee511481f8866a08f21bc942886927be411c47088651e3e1e5c3c993249e3f1f047619061108a205478f956b0f5a4e72830c7d90f963642761d28510d241b44335047a50a21a49ef916b0a8e145c28c88651a061e5c3c993249a0721bc3e08e0b1c52205442287d90f9616746c88d1a99bf070c0e681c919be)) (q (ReplayFast.packedGroup 6 0x519e38a8faaa4a31c2c7d54fa58e423eaa956c7171f553d462048faaa337139c7d54f9589be3eaa936c4471f5533762758faa9a9f13a47d5514791da3eaa9c9c4411f554c1621e8faaaa43110c7d54ea989223eaaa46c4991f5550a62468faaa9bf12b47d54d9189423eaa84ac4b71f55511624e8faa9e9751b47a5522da8da48b2957d46d245541b638b8faa9bcf219c8569062a947528c3f59256a467219c1f892329bff3eaca368dc71bfd54ae7d581a52a5648f2abbc8810faa539c2c593009bc33eaca36918f08ca516a770cee11bc255dc9114ee19bc237747b1535fa54639948cb50918e2e3eaaa02d46d280949067d58e69082649027efd46d24553a667d5886b0f32104c7685015aa8e15127a6d2c31e994cfe4368cef267d3e6e7d58f9b10d640543e5887f0fb23a647ef931b09d23be4912944707e23bec43288771f0a42449af4f9b9f5613a480a87cb10fe3e6c7c28e9926363beca738ee11bcd40567d59015263641b44358f9b255e3a4443f850f233a16ba836d06d1f553a667d584e90c793f7e7ef8517203d3f7e7d584e90c7a3f7ca1f8fab202a21ac98d8f9b255e3a4443f919d1d313f7e7ef944510ed41f6a368fab1cd2017c83e54459f5613a477c9445207d3f7e7d58fdf10fe4a8c274906d0fb24254437860510da3be40c78d90a12b3eac4328fdf25463e6c848cfab28da41b43ec887f255e4c6c2748f8524f256cca73830726523b846f3909122fa1e5c43c87c128aa1ee43908dbb2289379e7d5946d263613a43ca850f221e51546f383e32129405680a887f1fbe537c287886a9fbf3eac3e5906ca9bf51b47d590151f36537c7ef887910d613a431e913b2636421480f85450a9221dc432946303be50a46a3904b1d3216eca74903125465234ade8d4910da3aa4a90822d1cfe39a48a193051f1a4dec69f8e26a85340543e5887ea02b3eac2748ef929be21ac287931b233a50fc2d74d1b9f5651b4a2a9274a87f21ac3ca886b0a1e1f5467cd3770f813e3e7d5946d10d60ffc7c78f4aa6bf3644437523fa8da3eac28d886b256248fc915805f26bd4abe7d58cdf1f354b4ea3690631bbe4a7c6e6922aa9bf425ca6f863caa8341143ca87b8a91b0644a4654dfa8da3eaca6f88790c66550496982950772219c957931b20da20dc41a9455228a1ee2a95d06d10cd4b4e9698e112a56219aa6fd54125a63eac3198cdf29be39a420588650826481c794946d1f5615242a28d7325b636ec7fe8cf91b4250fca2a90eaa9bf51b47d588670e42537a969d54119be146c28b850f2562219491f805f10f2219ca368fab0e42537aaa0d54110cd482ea368fab1ffa127473555419f5613a431e832910f24b6c6dd8fab2a8241b281bd31b20b152469c78797076e20eaa8fc86f11020e44a8f538ba71622027e0cfab1b92372c7e0546fa8da27e27d5d46d10d1560e2839582a8ff51fc4354f978a323e5aa8cc1a521a1560e6d78548aae3219cab892251b2e560a743ce8710fd4a163ec8f00a4ef0a5493b511f87d2418a9e8c54b0b82418a753c86d0a523a9a9c5d38b1e0d4c9643c83292649373e6e79062a8db51b49e8911f250a21143a387b8a50b4a1443880cd1f0a48bca8c888128da4f4488f91fd10da1ee443387c11f561d4498d914b2432456c2e08548a8db4a1443893d1223e51b443f946f29221ee2a95d31b2a5552460669045292240da798d125072220fa88fc7cb0fb24a144388f85223e21dc91b8f331e62482c3ea80cd245e44eca4d92650b3a152288fd28510e23e143ea93d1019a48bca8c888126664e8c4334f318f9621fc9428871031e3cc406693ee9e633cc49e8928510e21f2c43f818f019a48bc8fe911f0f724114a4892d29e634a1443880cd11024a1443887cb10fe063c3ea87d727d648bc437913b23fa3cc48638ea11a3648247fd92ff0a913cc694288710f9621fc0c787d927a23cc291cd23910fd4af622d92bca7a31e549428871019a4a1443893d1202a063c9f7888128524e4c41487d50f961f648a390d127d644ec4378d4f27d221dc7fd8cdca727219c942887110d64f4480a818f228e1e5c06693eb28524fbc3c9886f1b56220443c939322f23c047fd806310ca1eec80c949110ed4056a36887ea28f4c6c43353d190ce21b49e887950f2621ac43c914720294f469e8928510e23e1406690d0a7a34f4498d8866a7a321b4433879510d61e4c43c80630f1e482c94288711e9221fca8c888122761e5c9a1917127a249b428d8f95233621947c281c1202a1eec6a79511208a3d4443b92ad26523e929e8c7870f1e45bc9e885ae9d370fa42a25529a27654a27e4cee31f9155b6a078e24a0f3219c836d28509d241b47cd907919be55b44368e9b271e1c2c38f872110f249440c790d1263646742da939b2b7a146ca338f771f123bfc9b28eb71c4a4ba490c84691ab23ea48f7940b247d4ba6432939b0a3621e495188e910ee08b48a681df25d200fc71683211d3249c47138cf521b13ade28d85b5281e366c6cb886f1e96573490c856b10ee4a8c75b90d8a6cb382c9b290629dff16d477f83e9247e382c83183291bbe365c6e84f899cd2017c7a5886507d251aaa33d2511d363e6c66f919d2736146c3cb883928ce3e246828864a4a33a6c390938f1f36337c43f92e110ee3ddc3cb914d1b0221927c4c44309d2) (ReplayFast.packedGroup 6 0x1ee43e092f91c3236fc7918dfd26e640546c6954f26de43b4825906529d2144c44092a31ba215247ea903105a20b642e185cf0a624cec7a78867057e4c147189274aa9f405443c879525f249449c7954f2a5e219c9ed82d924ba51041f88f4f06e6219443b8cc303be518c7d08d172312385c96a8e372112388c4408d2b2abe4de490d4f23a3de219a6fec86d26e71e5442187c11c32368489293731bfa3c8c2a293791eda21e497c883b24a24e3caa78f8510ce4344a209417210a3d3c43292a30da611ec43b934d03be51d47a58d451a6937f63e08dfd1bee3c2c703904920ce2202a0bd44110ca36843ca937310861f0470c912510764944aa78f851eda21e4825880929323ccca0b8e07108e3c1c78883f12a5e3c8c44091d321160ac497d832f066221dc92e8f4f029251d475290b32a794c9e8f78866998f21bc436818b028a40a466393269b4333cc4385097a12e3ca2a62c86d03164e240a281a52ae93a3636d8cd4a6db337443350e78b06439c8ad507ba07634d2936c86724da42b483d94929c0b219c6f386db244941ee3699072a97b151ca5e9510a5df4944a229260a60b4c1493692ee9fe73fcc438512990ca017c93851cd9d9a3b5453291bd14f22a548e68ee92251480e98d95cca1e721e4879920320f63812972cfb725ca220273ad2b510c947de7cd88669df314dc1f28546a80b4c944324e67a71e0a54a708878a77f478486093be9c5f38bc2b253bfa1fe4efa679cf9b10cd425692890949e533ca477d51f99b7e47e2ae2cf9b10cd4bfe43792ff2b89431e96890c7232d33be7138cef19e6399a8b1cf9b10cd425640b8840a2a721ac3ca9152aa833cac6e9d14310ed53264408391299137966f2886726364862a1fd43f0f9621fa873d43f0f9621fa874c79702564dda7d6c86f1f5a3d94736525990de511492c543fa87e1f2c87490e70b5a3bec2d58dd324e63ff47a588791cd23d44432854501d6542c43b954103be00fc69a4dd39ba6425487385ab0a921e542bc87c10faa458a6e9cdd3031a439c87485ad0b561f6495794050ada3adc43288791df23beca4c8e5929ce47c42a288812a1621dc992883f23ee39d489291fb26d9374e2d585ad21d2439c4368dd3255e502c2b68fa91df206442d287d90fae1f5487a87c11c323a326e9c5ad21ce43a477c81910b4a16ac6e988331df6539c799886710da3f546f690ad298a44142988da10f7251ac6c68d1aa1cf439c41b91811f0a3eaaa40cefb232d3eae8748fab10f216b49578d5925d2439c7fe85a50b561f643e587d70f2620b4746c87f10ce3cbc2a487b928aa151443b8e8d1ae64d048c59237228a368c79994811ec5439e43391810b5a43a47d588791ffa16942d587d90f963e943c9887f255e439c0c892e91ab2449477d91971e661ee4341948f0a9215147468d7323164514a878d9f1d5244148fd9028a91f44eca4791f7210d46068748ef89f5716b48748fab1f4a1e4c95786730f713eae43590e90b5a16ac7d58e6920fa46047a5886529e637527d5c86b0f9621fc7d5819121d216ac3ec88671e5e21dc2a283e9240e518c4328143028203aca8892372b920da443b886503be03ac938822d1f42347465d93b9249e486c89c8d2b01960b6a903c86710d61f2c43f8fab032243a41f483f110ca21dc90380eb03be00fc9ec832121b249c467a8e27060a57227d5d0e91df136de6d08db71109547672c81712a3932fe0d690d0a8df51bc65f8faa9b9f373c7d55079a0f23eaaa36d46d19c142ce8598faa9cbb51bc72e51b7a36e3eaa93ad46d24ea3eaaa87d46d2a1d56b6ad68faaa45351b491451e7a8de479aad1d5a31f554cd699a8faa99ab33547d54d359a6a3eaa8c7d18f1f55510ea218faa9e733ce47d54fed9fda3eaa72ace551f5535166a28faaaad351b4ab45361a8de4d82abed46f2af953eea7d8faaa74b4e947d5505da8da41729a5d34b1f55524ea498faa9a6f51b469b54d5a9aa3eaa8c4c4451f5541dea369076aa9f553c7d55517aa2e3eaaa35d46b1f554db69b68faa99af3eaca378cd6a37b3eaca3791bc9c9751b472555bbab763eaa8ddd1bb1f5555eeabd8faa9dbf3b7c7d551c1a8de4702a78d4f11f5543fea3790fe9da751bc7694ed5a8de3b52a67d4cf1f553db67b68faaa25744ac7d55531a8da54c2875d0eb1f554f9e9f38faa9a17342c7d554d7a8da535aa83d5071f5534e6a368d38a9c351b4a70505ba0b63eaaa72d4e51f5535c66b88faaa0e741cc7d5529fa8da4a7aa4fd49f1f5544f689e8faa9d7711147d55469a8d23eaaa2dd46d28b55176a2e8faaa88f511c7d552b5a88e3eaa915d46d2455512ea258faaa7cb4f947d553fba7f63eaaa06d40d1f554f6e9ed8faaa7bf4f7c7d55341a6823eaa9a6d34d1f554cc69988faaa6774cec7d54d49a8da352273cce791f5547be8f78faaa28b51b48a25027a04e3eaa873d0e71f553c3e7878faaa2a7454c7d55143a2863eaa716c4451f5539b67368faaa1e743cc7d55181a3023eaa829d0531f55403ea36900e9fc33f847d54fdb9fb63eaa7fed46d1ff93fc6a368ff09feb3fd47d54fef9fde3eaa7c5cf8b1f553e7e7cf8faaa81710147d54fa987fe3eaa6acc4071f554ba62008faaa4e751b49394f699ed23eaa930d46d24c13ade2098faa9dff1c7c7d54f898e223eaa7bbc7051f55)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc6f3886d22823e140a290212636416443b822d034a3dd4a6d951110ca4ce468294bd258e518ca3a8d33199e3a34aae90630a324f64a6255118a2e407aa6dc7970242536c8724de7a9e221e4989886b2042379c738952110ca3414a5e9511268649b4928883a9bcf379c440931310d653c443c902120b221dc1168eb9271e4ab49288eff1c0a385c1f4946325462194a0493389d7353c49919313108220ec70a9273255e3ae46fa8e6b1af23e641f792a89bcf4c4c435932310de53c443c90211dbe1f8482791e3101255fc95186d30db61b8c43294931bce21dc682946324ba08b49ec81df060a34d49f08797107547268e491e928a62e42991c8672646220440788430f1e4d7477f8d811a5239e484a8f9b2af63e149be94a5247a57047a7886528e254841f48ee120c64d9499691411f594c8e6c094f110f239e4989886b10ce3e6c4388f85246235947a7886d264620ec3cb9343294a21949ea93c32ab54c8e73c8d8110ce3e6c4388d6510da3e149188f4f231e4c8ca90911ea64739e46c088671f3621c4989886b1aca21b48c78f8524624c8c9519095247a44ec7618f4f2a8653c443c8865280e34141908ddd2b9a418c43b9463045a4ff481d4ddd90da524c2c18ddd22094c8e7a7954310da39e47cd931310d6360443894f126462194a528d051076463ca5490729d8721b47619343294a52c499688650db64c8aaa1c86d1f3621c46c08f85247a425443f95431d864c6c7028ee320964d0c23b941c9b03360444094f110f234a473c9095262621ac9a4887f29d2412c951886725c24c6481094930db621dc7128e6d045a38dc75990b11e9e34e47a58f731cd242e4a8893dd0a3215129a4d3491c824d0c3cb931310d639e4a7888791a52219cabf88651a0a44342a3952f07e2497443b830703be0c14a3195549c834d24989886b1cf253c4694883b10ce55fc4328d052952415a9a4d31310d636840a08f851cf2337c6c0888129e221b49f793491076210c89290110f8221b41a68f85224a06b443c8e412486051c9b480f91f1a4dfca5485469c83219c43c8e41064e3dfc82453499b42337c7c28d8111024c4c73c886d27de219c0d6834d29e221e484a87970f1e4d247e990111e220b2416582c71f9235bc4328517203d3f267218d4b1f9249748b553499f0a3bfc9c7879710ce3d3c43681ad10d63dfc7718e43269221948a68d6f10ee411481f534990ce54841f4934920c614e495e8fb49b0353c4694931310d6203c9ae88430f2e1e3c67988711f0a360443393df245e3dfc7718ffb1f8646a47219158a3534ab49c7880f231e18748db87ed23520b629efc1c128e24f7c43b83f10a8d4566a78880f26ba210c73c8cf310e24c4c4358d8110ce3e143cb922f22b23dfe7a7938f10f24e8c43b822d229a2194a90932307d214247bf92d328d636c489e9568a2b34564435878f0f2e4e3c7fd8fc3223a21946af95331c4d44761f485170a89456667988711f0a48bc7a7878f0f2e3bfc956938f101e38e47fd8fc31e520b648ac911d10c9456643c9499221a35bca569159267d54ce43c9533221935be43c886b221a357c8498d6f19dd3606989886b101e210c3c7879726ba4e3c69494f12572219c9d18d8122ea21da9bed37d262641e4435537d9f0a48c273cd0951cf221c49be92ab10ce44ac98d90471e02395443685b5281e063c9a9938f1f4a3bfc712921f248a41bc9ef913b23fa466443b8f652981487e989886b10ca21e402f85190a36219c98d8f4f0196034c794936529ca497443b8305045a453418381df28c6487c90d879722523e847138cff10861f046788015001e33d48fe8fe723d94d4e73c887126fa219c895886d031e4c6c955884126a64c5494d52ab90ce4c4c4358e791a5253c49be909522564c6c8238f0110da16d48bc940f10ca3414955938f255a370477f8e249b8321ac438939d1c86219428d931b10f23e140a081431b8248247a78d131e524d94a728ddb1bba49742a1887724ae08b41838d6303be518c3d482d91c4e44a49528881002a43e2904d39d10e24fbc8688881227647f4904914b2945344e432886b263621e47a781c11d2a382c6898f29243221dc92e92bd060e358c0ef8fd91c4e33c489452aba25621b473c887126363e14420935325363d3c917537d90fe4df484a88672556412a9bed393281d39e67cd8866a53749cc2f985b4a5534aa494d5313a62647bc4335313a62639e49be8e9110fd4df66798e7926fa220443394fb1aca21b2a7dc795262653ec8ce8cf3032239e49be88811fe621bc41d8eff274a210c40a938f1eda46dc3dc87c1208a36fc68382d91e9e0afcaa383e307de52a4734928728fe1794ac6537d8f2a20ec7b6919d19e639e49be886f228221b4421880b2a8e52a4aaf8e691ad946769898e79233a3a4443f519d9cf24c4c8ce886703223db443c87951076210c91e93a123fa21b4abf886500be52a4aa3d5470a894c4e67988709cf339e48f78866a7bf09a49ef51fb90fe4674438819123f605140a3903910de490c3e05413a31e46da73cc50f1cf15256a4a94129cf339e443f879510763db49bc94a90a894afe95f93131fdd40ee43b81df1cfe34d4183903aa9534e3c43c88672a5e0fa41f8925d10ca21dca54830503be518c183937b20f539e67b687951cf220ec421938f24a2) (ReplayFast.packedGroup 6 0x21dc6a29475045a508c7d0921b1ce216ec433858d0bda48146d382d8a40b48143708cdd1bca41da7b0c86f10d638443ca850f2516155ca0688651da239a4a3e8e9910f245ac7b08e4326ee21dc6a28e7f28ea08b48a181df1a7e508c8989271063a39c40b38e270b76219c67885ed0bbe17bc9b3958f22263d6a9bbc86b0f2a143ca3e8f4b208a4ddc3df4f4ba2d6219ca6786e31d2a0b4273fc87728ea39fa6f6cded1e9545ae951916b1e213ca68b592a31e2151f643582951e5621e4a97c799205d54e643685832a724ffa84bd31b1ff932dea1f85baa0b721bc2c1912b20b632da8b5d16b04d221dc84b88712a5e151ca3e8f291e9e4344a0ad4152a4945ae1348877212e21c4a9785450a3245aca3e8f291e9e4cc443790d103524ccc440533184d221dc84b88712a5e151428c916b28fa219c794919b1e9e4b74998933311014cc62a2854725324fb4947886d0f7e160c82b8685266254e2788c87f0f96412a75dd4f12b8a21c40d6818f10ce0ca49f6831d06461e5c1a691351d760ebc4358f111e0e0b248cb838b1a961f0471387ad0f4e38e4a218e2910ca33f415a93b9286e4bea6aad4f1052a571443881ad069a063c6aa886f29920e441dc8f07066a0ccc66c90889aab3554a7895c51fc2219c14a935f10ee4c9480c886b1cd2143c6b6535f869a21c40c78f29263606b479783f10a32151c9f68e0b20b24d7c81c91bf27123a8a6aad5c510e2063c7a793ec9fc33f844324cd9a716055466c8d5503113f8643383e90a2e1512a78d4f110cd3beea788866a62737d493954f19f3621c47c294f1262621ac991886f1df6411c98d851b0b6a56f47f0917910ca3414827886d2a560694a8c8f8b02823d3c0658e931e523bd496383f12b9a3a542a38d9723ae3e749668edf26d53bd6991931310d61e5c0908843224a5402963c87910ca21dc0ef822d10d649f49639013021a4ca477a8f9322653a4e7cd88711f0a4c8c437931310d6413c4369519019654ac0a08f8b034a3bec7f088651a0a411c28d94f110f24c6c8bc85b52b7a36ac6a393cd1d26410443b904b197a08b40ef92a327021e5caae927d258e518c086924f2b023e829c0c8430f824494824504f9df63f844328efb208e4c6c6d5904f27024e7477187c11c324232827cefb263645e4989886b264653c443c85b5209e1e5c19393091076210c8c7917d236e4f6a8bed1251dfe494498d886b10de3e6c4388f4f1e524d94919925d10ee1f0418293291c3245f49ef9500a09f4c4c4358d05208e146c991886f29e221e493e904f211a1e1c70c87c0a09f4e7482b8e4307e254bc78d8877060e497277dd4f110f23e6c4388f85262621ac991886f1df63d3c66e8fe927d62204436904f23c655fc43280eb2922415c1f8847310ee3a9c9ec8d32a9233e6c438932310de3e149f5886d0f2e5244984883b28260b4277dd4f110f24c4c4358efb26724ad46f388652a4240fc8314de7a62621aca7888791df64ce495a8d051bce56b4a5e883b24a2524c91954bda68652f26f3d4f110f2379c43f931310d63bec99c92b510ee09a470a931b1e71385670a9056a6730fa41f8886510ee03aca319338a56b3e6c991886f262621ac438886d228205140d28efb1bce21fca7888791f0a4ad443280eb1a0a4c6c7ba9063067a536c8eb93e11c863bac9ce854aa56b4c4c4358f9b10e24c8c437886d028a06946f3887f1f0a548495a944b20c621047e992731bbe4d3277dd31310d63e6c4388de710fe3e14991886f1ce23bec43292b507d2418c6ef903f10da06940a2944b10823f4c939934d9bea43948148d93269a028c7cf8f9d1c7621dc71193291a29512e7cd887107d2418c81f8f85264621bc436951924a23bfc9b2944aa3af4c8c4378f9b10e221b40d28f851c2a413c84688131dfe220495e91d6a07f463c70a957e9df7379c43f931310d63e6c4388e711df653c443c8f85264621bc075903f1fe645040e7923d280e3c3486c888110da032c06981a7064e3c6c76f923321c140fe738903f10ee35dc95a83e925a60f4c2a2503fa62621ac7c5808b1a0a4c8c4378f9b10e253c46f3887f1ce23bec7c283f1207e5734a138547244a411436c91fb199e1e3c3c3934328e23a0443681452ae9333e989886b1f3621c40a080eb10f24c8c437883b1086333c8c793db224a424c6af82d9038234ac68093e127720d4466351fba62621ac9918f9b10e21e5c09094911076210c8fd8d429aef39c46bb83f1207e19649124d779ce24c4c4358de710fe53c443c93d9045a03ac9918f9b10e23bec6bb916b22fe418c912874d1a661e5c09094911076210c16891fba31e44940e0886d23f64392699d4f110f208b4989886b1a0a4c8c43792c727c2333c7218ee29aef4c4c43580eb29e221e4991886f28c649746bb93290f2e44326f3cf9b10e24c4c435932310de379c436914120424c6c82c8d331b06219443b8f85264621bc4369519034a05b46b485450b7651d4ac18d770f1e4ae26bbd4f110f221dc43281df262621ac682822d107652a46bb8d349ad353c443c822d262621ac7c2932310de21b4a8c8145034a146428392b91086333c3e091251abe3fec6b490e4a57353c443c822d262621ac991886f0f2e1e1c77192c7221a390c9c782c727ee3f4c6a392b91e0d34cea788879262621ac7cd88712646)) (q (ReplayFast.packedGroup 6 0x21dc2a285491d6e21942f894631dd621e4a4c925d03be0c1caa5946521ca4a5c8a98e592772485a8a9c36d2a8a0e5ca78559199e65644a74d027287e4c8a7f6d32f287e0cdc77d532f90ce4c6ca1f887f204e21ac679916b0a1e4c8c2dd8f492b7a4cbc3ca8d6d1fda48f486894f1279a1ee4a74904b22a64de443c8f4f28fa21dc6a290450db62194a3a951b20ba077cadd8fa0a04f50fc8138efa9f3f50fc41e9273224a4a548728f9f02be4152813c8672636547443f90271c2247dca1f93191e9e53bc82c88771f0a3c4474791830db652ec3cb832910f23e947878ffd28b641746fa934b10de461ca1691029ae71b6c7365319a87e5474433902722d621fc98c82d11e221b8cad38876a04f409c1638f4f2a3a21fc6b9886d287e43b4440945910de06a41c8911520c95166433931b287e21b4a2c887f1a721b6c82550279ae621b4a8e829510f247dca1f90ed1102409c7c28fe8a04f21b4433943f10de439c2c190271e7620547874f3b90fe21b49ce8f3b20ae1f94ab792c89ae7219c6b981a510de50fca8e887f197e2204a5b931b052a21e49c792350db6516c23e8cfb0a8935cea1f951d10fe32fc44094b72636062c14a8879271e43447a78ffd255e33ec91a92db1ab215142a485bb0db61ebc3d88d731b364d047124cbf852a21e4a8e943f197e4b6c42a9064997f0a5443c818b197e3d3c433931b1ffa399c43280eb035a5474a1f94ef058e0a1443f932124163c1c1c8886f1cda1b6c9248ef6a4170d6c0b993b92a354c8614a8879031632fc7a788672636399c43280eb035a5474a1f94ef26420b1c1488285271e21fc905886f0722351c783520b90ce4c6c82c88771ffa2194a1f920b1cda518c36d9507261a3c5c0f3904102be4852a8ed51d25b636bc4368e11032240842d4851710ca1464283851b22d647dc8a58fe711024fbc0d691f1069a3d3c89a929120b2422c16382cb059a21dc0b78fa702923dcaa8ecdaf10da0644810851710ca50fc43c932506520a5443b951d1e96452c6aa88809e973f0c7a54daf8322408428b886522d647dc6d7923f27de4a6499b928f25b621e4992829510ee350ca85917ea47f38440c890210b5236bc8b58f4f10ce48fc3cb832910f235948968f33232e48043f287fb28be51549ce8e0b24323c4c3d283e308ba3da487592ae9acb0ca443c87971c22064481085a90a2e219428c85070a3645ac8fb81ad23e20d346b290591e0633ec1c59135024e21dc18290df24de022c040908b252240447f383ad29f23dca896cf4f204216a491f832910f2219c2cf918d08ca1174230845928be36eea3c8dbaa47f3d3c7088191204216a428b88651b5e167c8b5923f232e47c4799918d225a4b6c4338879264a0a5443b918f1dfa48cc939944510dd44b6433859f0b52463422c846108ba119428b88651c2251e46dd8879264a0a5443b8efd07e244b49474dbb9ed24abc9748d5921d6434c6dd9086a47f408428b88651e9e143c2d48e11247e07044338daf0a3250fc900905910ee4c947d88ffd19f64b6c9ca944f0db652ec73682c72a3e21bc08494e2a89f486440485cd0ba6513c1c8928e9b5f22046d787e12042145c432943f22962024732887725b64c926d7c867032238448b591971e662204810851710ca167c28c914b1b5e43448e9854707e221dc96d9324a3a73d3c2a1912d26e936be0c891971e6644ec0bd908726eb4dd4440502183223844a1f886726363a6c7978549204215142dd886510ee35cc1f795bd264a3ec46d7886d23a621bc0d28eeb27f23c6c713902d28ca34828e9d31b1c2245ac74d886503224084ade816f10da474c7fe8d9b28525234a228e3d2a0640b4889888123ea4b6a71ec86d01164c6c9dc8e3d1cb20d547b48e250db64a349868ff6a3a747dc7a7959123a621bc68387930f71341e3418d072a1e1ec496d4daf832238444339021263650fc2dd95bd02de3a6c4328f2f10ee4c942a2946307de15246d78d7322d6439c296853325ce3d047a78cdd1f2a49dc3dc90450d06341c8f982d321d6432c93082851afe4ee486795669e8336bc4338e9b10ca4c9429992e710de16f42e285c30b8214b40c88e11204256f40b78fb1263648647a08fdf02423c6ca5d917b050a4ee27efc5c124323ff42de85c329fa1ee43418fdf21d6368c7549253224a49327a0c8671d362194992931b1ffa40848b581911c2247dc94e87b90d064d047a08ceb265249047efcfdf1a9220c498f8f629d37145c74d551d90da45aca8e8e111ec2465c8f885070a32145c2d48f3311023fec432900310ce43447a787c125b61eec41788391dc64c9498090a5255e49cc43b8dbd1b1235e477c83f11b6e151aa8ed43f1df53d86433931b10ce3d8443283e90a893d868b58e1123e2220472c91972b6650fc07588671ec23d3c868951d1e5e540c74c88769ec303ac708943f0b7656f40b793b91c7e540c74c88772b9a365ca724e99a64a3ec47878e27224a203c8fe9344a64721bc991886b0a1e21bc74c887922d63844a3e879525163b44a06854f10ca3d8443f81912932465c79988672636439c2dd886d0bda177c2f791f111023d8c3dc90450e8647e416882d91e9e52b439d92731fde37346b84f6190de21ac3ca850f25165034768947d1d3221e48b58f612a2a5254a1192f91e95508e4328e6910f2) (ReplayFast.packedGroup 6 0x3e1491e53ef8a3233cc8b5886707e24af49f78de3279a1ee43dd8e130a8d4af643383f1263645ac7bb8f4f1d2a418c81b92330db24af443f818f069a3ed481c93709eef3ddcaa495c526da21dc7c3886f10ce337c9f78f4f26bd337eaa48cdf10d63ddcae2887126da21dca6794c9212e21e428b886500be0ca4a26886707e2151c8b582950a3649f428c8f8710de51140c78dc31b9622048a5881b0f763f0c6a08de305b2357c0e092c31ef64e248528fd1250553269b688771e5e219a7c3d36d10ee3e1c79788669f0f5524ae28871031e4fac7a7936d10ee219c1f88f872636418a7c3d549212e21e466f886b1eee0ca4ae288710a2e219428d805f1f0e0a540c794c922963f0c6af91a306a64db443b8e3f10ce0fc42a3902d0a32141c99987bb20be4c2aa64d36d10ee552466f886b1eee5714438818f27d63d3c81b916b212e21e4194851b0a2e219402f927d02122204a64834d20724ebc81a51a3a34621aa9b6ccdf10d63ddcae2887110ce4c6c9b6909710f20ca414a932510ca3c2428b90dd29754db6aa48f77212e21e47a7936d24ed5526aa488711f36219a987ce11076a4f9c98755499eee337c435909710fe1f2caa48865264a21dca248866aa9321fc99793e6a6174c2c2e895489eef3ddc4388f9b10cd3ddea06887f1eee21bc0c792512a323d3ca7887d9287e1f548b5886729ce47c498d8f33110249cca3b880d1be2531a7bbcf77281a21fa9f7c871031e06b48144f77a4a2425c43c8dc31b9653c47bb8871295e063c9f7902922d622040d2913b29ce49647998ea11e9a469a7bbcf9b10cd337e4338cdf1eee3d3c98d8dfe9eef425c43c8f771ba621dc1168ed9281a0a5479482d09db3374c43b8f77212e21e41168cdf10fe09a493b82d1271e205c76c4dd3a90e219a7bbccdf288a3ddc6e9886699bf337c679887099bf337c842887699bf219c98d8cdf2ac236846f65561a12e21e47a78cdd052a08b48b582d09b43494484b88791b4221fcab08cdf052a450c3cb8d4e9bdb37b4957508590ce143c8424dd3a6363374939556199be4cbc41688670a1e411a66fcda110fe1f2ca784da190de368466f818f034a33cc91e4cdf99e621c276cc795107d37aeaa5928a9b4321bc6d08deb1db2494466f818f0f2a143c41f83b1075e4fac7a788672ac23cbc6e94ed99bd649443ca8ed90fb21f5441f850f212e21e414a83b921d21f0276cc79510893b6e7398ed51db63a2c76c8af52366476c5498ee515e247447e391c72392395c76993611f9a471472e93cb19963b026f5c86f1bd637d48bb818f2a323d3c939931b10cd45de6798870a89321fc37187fea12f425c4388f9b10cd353e3e58844a12f425c6a7886f034a219ca248f4f265e45dc9a08391266d4d0696d931b110233ec3d787b10a8a0f8c1f793411ff945de98d917711021e4c8bc87c128ee3fea8bbccf322ed5126679886f1f0a4faa6a7ccf31b8e372c7b494af1a9e51247cb54af9b86371c7a794ae9a9f45ac7cb818f10ce353c0d6913b1102496440d95771e1d3e5e997887f25b6219c6798dc71b963da498d8e5529d23e5c7a78ffb11023e149f6540d8f9653c2814d0d110e145de43f91771a9e21bc1c8931b069a371c6e18871031e54647a78ffd269640a40ab91bf2901353e98d8dc71b963da4a2294e91a9e3d3c438818f21a145de0d681b510e221bca228d4ea06f40dc43353379b8e372c7b48dc326363ff4a74934b2052055c3e591dca9d3370c6e3945aa95f219c98d945aa12f425c77d87d90f9621fc0c78793295e220443393ef069a4c6c7a79480a12f3e6c4334d4f9a9e425aab0ce2d255d3fa619b887ea4633d3c6a79230996f160c65b914ea04f409c679887110ce3fa4436818f031621fc98d850f2ac13fa6433850f21ce33da813ccf324793ef6436886f20b63ef2997d32f22820cdca1f8efaa283219c8a0932f032233cc8138f4f1fd253a2813d31b204e21aca1f933722ee3bea99bd4e922824cbc99b834d10da0d2c1a4902710d61e5498d943f035254c4a06887910ca40bc734948722d6143c43b90e722b64a2c2a29143007e077c11695bd24ba4dec69f903b1c4e552c07494fd1f3d4cde813886b263653a4a988879266e4cbc813886b22821e540c8943f290e45ac28788770716439c8ad928b060e0c14ade954b29fa53c299bd32f204e21ac8a09337287e21b4a43850f1ada21dc75d9142a66f53a4813886b265e50fc77d8e1122824cdc4368867263656447a79177035a0d340c88391028a54c41dc8879063a0c8c2879544a66f4cdc7a788672636409c435932f0f2a45047c79531205e39a4a0594a908c211748fa87c0a953219c98d943f20c652a43e0884f10894cde813886b10ce4cbc3ca9141032233cc99b93ef21a23fa443790e7278a1f028a0d43f1df6409c43591411fda4c8c287916b265e1e54a068ed125161ee42a28fd50a922194734940b1d6e4114a85853110f221dc0ef803f1ffe0c14183954b10ce439c8ad95bd0b82170c2de924d1e9e3374796524da6361e54287921924ea449492694a91a363aa49395275a63622047b191f9263e49d43998da31e7e37349395141a87e409c7f6886b0a1e219c8ad85c50a913fb69978191204e21ac679943f10da219c98d8fed22d6143ca7485bb034a45040a28795290e40bca06928b26f2))) (q (q (ReplayFast.packedGroup 6 0x41f479991cf0a3649f48c795bd0b3a53f4a78518f8f2e21b498d8f33239e21bc82d945d231a1f5c8c790ad24e636447989294a39f4c6c436858319ee473c8c7918ca9c333cc8b18afd1f8e21b486a932f263645e486d8f851e66416c81489d101a6032c7a78c6d22de4c447db8fa529c24abc6ac8fc51ca2473c4378f1b2ae651748ed85b8aae7458c7e695bd2a0253f41de9572a3b74c6c3c9886d0b3a463422e846108ca11646dd87c0a39f4c6c4368583225633dca7487d7215a46327e2d51d22c633cc83591cd238a46f47738aed23ca335ca508b8f2b424f8cacc8af51f762a4c7748af11f72472c8e393f31f8a473c8ed91c91cde3bc45c28b8328de07cc67491ad1d82389c6ba8e330282391494e8e2910de1934a87505ba2c644ec0d4905b1f7d4efe79987d922d6465a673c7930f713e0698d8f80a433219c98d95cd29ca1704ae2527590ce443c1f183ef287e4c6c7c0850f0a9221b4a5a85c123f222147ca927524313b2e433845924053e0628785b8a03321e414a90189f9b32249ab8c8a9f8f458c9978ae49cc754747318af51f763f1c8e3906b15263b945788fb91f9a47149f98fc51f02476c8e48ecb1daa299453c8a8f1dce2bb48f291df294256845c78e6f1de2339c7e591bb277d45068b18f8522d64504437880f10ce4c6c72a91791ff61f043dd87871dc640f49ab91971e663c248f890c7214a4b743108dbd228a20e44198efa9e1321bc436861d1f794f4e28d85170a1e4f4a725d4cf10ee392c4408f0910ce21fc370930319ba4c6c90c944710ca3a1c436943924d63ddc94f8e69246a1f44a1f8e251b2e364c2dc92730a0e4e3c6878f6e9e13392c43b8f0922c650349ab8f85246e3ccc868886d10ce4c6c66e9219244a46ac230846523ea4a7c6bc946ca53f4c6c66e929f29ad47d61f7888110da47d485f882f0f8142fe44090a5217e1cbca8650d1a2c6219c98d8cdd0dae1b3ca5d938f24e643446608f3ea1a3458c89d82cf21a13c2643b8e4b281a219c784910710d64ab47bb95850dae4c6c66e94d724e648e46cd943f22b5441e8b193572546441c18386cf0dae3e1491b83532636337484894ff29ae516c9a5923910de06940a28f189e13458c9ab88771c9650347c2923706aa2204433931b19ba4864784922510ca518c1f183ef1c2e38ec7c494d724e639a46bc8d9f1fda47d43eb904723fe146c0f392db0f7621e491d8d0e9fdb4cbc8b14e17a2c6219c66e931b1eee385c7f6931ea8db4244939531f90ce337498d92191eee21dc725940d263e38946cb8d930b6a20dc939531f90ce4c6c66e8f0910ca21dc725940d263e219c98d8cdd255a51b43a98e690d1a3a74687540da2c633cc433931b19ba4ab4a3692731cd23beca1f87d7281a3ddc0c7923924323c246c98f4510ca38943a98d0f28ae0b3c8145239a2c6063c7bb931b19ba49cc9ab92a30d9e561491c945b1b3621bc2dc8fdb0a1e219443592b727ee4ac2a06c8811df61f5ca1f886726363374436916f281a1b3c6fa95852af24fec8568587286537d6433931b11023beca1f916f0faa337495692730e4e37d47fd90a0a81b220477d87d70faa219c98d8cdd255a49cc90c8e171e8a37d47fd90a09c97219c98d8cdd10ee392c956940d2b9237fc69b958529d9445e8b1887f069a445aa76d16310ce4c6c90c887f1df61f5c6f0886d04d253b2ae4ce4b281a4ab4433931b19ba21dc43795c90a1e5202ae4d163281a21fc77d8867263651b49568cdd10d63e14a4095c926524adaa40d16310fe3bec3ea8f8529020d342a48cb9276d392e43388771c9621fc3708fdc9c97392c67991631f0a21bc77e82cf2531392e8b193571f0a48dc1a6886d10ce3ccc98d8cdd0b0632dc8c6846508b2118472590770dae33542a183ef24ca186c7fa868728f21eeaa8eccf316ad458e6798870aaa321bc593933d2aa132e63c38cb90f8139b67368ffca3cf472c8e353bd9ce63b549de8ce92182479a8adc50f22b5511e43386e119ba511a9abc7cb26ae458c438951d10ce384c4358e8d07e221dc1f48865264a38b47a48f4f25b64cbc70ccf0f1c321e4c7d291dd1bca4e7482e8e070db64002746ce1310d64d5c8b188712a3a219c7a78e8d25a2382c19b93e723ba4c6c81b886526ca21dc9928dc724a21e4c82e4e0b90ce3d3c7168e0b20b221dc2a394ff28d639ac7bb8df510da4d0c42254ffa4e63ff49c78879065252ea968c8670ffa38b49124f498f96458c4388867265e4e6aa8ed51d0a32458c43888672a3a1f1c997939aa03f147480f4d9d8f2650549928d9d0a8d5476433935722c621c4709886b1f0a40a489d951d0f963d2498d886f1b563a5c4408ffb101e1f043c392d0a6af1f2ca785429a852523444093571fe9384e3e58e12ab8b3ddc4364e139c2657144384e1390ce4cbc8f754d7a636535aab6c6d32ad94f3636987df10113d467a885110af14a7e7c4929ea4770a24685923aaadb4c6c36d956ca7df33cc9f78f8527d94fbe9f788770a2e2194287886b264a06b49f78877279a071c709834d29fe146428392db209244947874de58da6379440454ff90ce4c6c3ec943f0b3a3d9c91b4e138a0e1464287886b10fe145c43293ef10ee4c9496d932f10ce4c6c0d68f771c261b6ca7f8e250f96351c8248391281e21ba709c87f0f96412a9e6ccf3035a) (ReplayFast.packedGroup 6 0x4bbc9158f4f19e648c4930949f25ba466c02f887900aa0134997916b28ee465c799948d239622044078f63250a220440791971e66339c6c28d872851339e9c78e2d19ce411434182d31c56543aa46d48d23363e5443c886d200e439c29990d30a6214b4973868321e54bbe74d88649c2339a494293cd1ea23844716812925de47bc91890270bee17d49158d0b20fa3bfc432952907d2488ca8b94bb10ed38462878e691c2147be9308837265e47ba836d31b20d9384643587951da141b666e906d24554a163ec928510d638448f75285876a1f649428fe91f220d1c9e6904b28561b8c36986db1ae621dcad382d11e9e3c3ca498e251ffa516c71b932510723dfc79388650f82220480f8ffa9e1f205c9288f0f201e5012942c7d9250a55b482552858fb244ac823886d26364a144328f77255e4a2ca078eb71f3a21dc99287930fb244ac4369047255e22048a587c09d6f1f644409047076a452c942886522d64b6c3dd9325208a21dc74a82d0a74f55b4825528b8fb247bc435928510ca22049458e5529ed4a2e8a5887900be4a2c9d38876a5174f3480c52afa55e1f647f490469ea31e542878f5110ca4f342bc928b1d6e3cac8a691b49ae71b4c6b953e99e9e337491783c105ad4f3699793cd26364fa41d9879722d64fbc4408cb710da3ddc9f285b9208e16343e59599232e1ee479991f310d640bc94594611f52153c2ef85ef0fb63d8c8fc8e25257e1cdc8c58dd920e547ce997916b196e21b49e693e5208e1f2cacc83b327de1e5c3dc931b0a8a0ca443c83e30d1e1a0c8cb8f33076e47cc41694291ff94f969f788810f2e452c3e04cb7a79a4c6c65b93ef1102452c3cb87c0a7df4f3498d879727de21b465b850f10d60ca443c93e51b8a372471b8e6d1e9e33749478f5710ee53e485a528f9e9e4a3c7c28cf2a51f44ec798928ea7cb4f3498d93ef10da32dc287886b27ca3c0c61953e5a7de2bf49978ae5279a4f94739886d2b2e4c6c65b850f153e3a2c57a8fbb0a3221ac19293e315263b945788fb923ce0ca45e1887927d24c4489587cb28d243547db916b18da0ecc3cb8dcf22763cc4592928f1b1e3d5c9f98877173254d453890df277a33a48ef90c1294243fc9aa95a1171e47645de91eb23aa47847e58e491772448c72994cb1dde4e749ff8e0d2371448e3e5912321e23e149df8f089b9f4cbc9f7886d279a44ac3e5931b196e143c435832910f2160c1d987971f0a33cc9518f4f231a3ff46e7845d08ca11842a18f691b76421c3df861b0d0645129f7d32f22d60ecc8f887cb27de411a8f8d59923e1472eacc91cb21914a8e7999237232e21dc95183f12b454d569aa93e3238239429e6d32f279a4d14440886f07661e5c74f886b2a5e47bc7c0850f290e443c43c902f251621dc1f1831d06463ea46d9882d28c237e46fb87b90a924b8c93a95990b8a40b491b853f1dce1504aa58e2ea4eb21b42e192749d3f4f3443783b31d3e45ac7c295b2a79b4d144408797265e4c9c98d87cb10d6412c9e6832925461b6c43c8fa5076e3d9c8f9905ca68b4d14756886b265e4c9a756cead10de4d14798839102424cbc98d95011ecd3ab64378f311f0a48f29a2d345239a21bc79883910f2e3ab443591e510f20c8c6f5943f22b537ae435886f1f02143c6f595009d5b4d148e6886f07220ecc756534587663e14864d16b232d456e4378f3107221e5c435952f0a1e456c43c928b2a0204648644f918dc2412aab6d12b2b8a55b29f6c88119ae4fb48e582cd1e0d4a66436888122ca53da8f9cf4f23e61ee274fc3af1d5b437c19488791f0a4c6c71c8ead29ea21dc4408f311d3e4a647c89345268e16e47b385b51e9e21b491b87d71ffa3ccc9a58465231953d6997917929e935366a690c2a3cb4cbc43391e510da3e042c2850f1d6e1e64a5995129b3b36748b14f7f9efe458a95ed2bd22c54fbe9f7916299e733cc8145529aa52458aa8ed51d1db55056a0a9162a7d733cc9f552afa7de458a997d32f22c5461e8c39162a97752ec8b15075a0ea458aa4dd16319e6526a7c2cf8522c54706a8e91c0a9435474a5051c399e64faaa7ed4fd22c54fb667993eca5bb4b748b1513ba276458a8fed1fd22c53f367e691c29f9754747e5529d99e64a7294cccf325313cc60d491629b23050c8b1549f8282458aabec1c722c555ce06591629d2b3a548b14e979d2e458a8c7c1a522c5335e0d69162a47b33cc91e522f99e648ba993c7cb23dd47968f287cb22c64cbc99351e599e656649f58f4f10ce4c6ca985513a2c6219c98d90e70b5e16e43ea95bd28c2544a8e2c7d91fd247ba832d1c7232d4d5e9ab9064a0974d5c8254ee786a621fa8e6c34910fd471e1a5887ea3970d3443f4ee9860e21fa8dec30510fd56668b1818f10fd41ae19a887e9dab0ccc43f50f3a9be43caa9cd53910dd4c069808880a5a74b4c9125517aa2e219a901d20310cd439e8738cf69f8337147e051239f9a448a766cecd1da939ce7398ed4a3cf54748f34d8faa3a363aa97c86b1d6e54ba7f2cfe522c5473e8b1951d1e66473c4378b2715fa21b486a906b263645e49f1959915ea3eec54990db13a246f47748af11f72472c8e3905b22de4c4454f91cd1dce471457693f323ca335ca508b8f231e16e487a95bd2a0255cc3c394fd224a3944abe949f1865463e8b1931b10ca)) (q (ReplayFast.packedGroup 6 0x4c44532933d253a33cc57e8f332376394453c927920ea527c6c895931e9e554474d85471d8216748c692d3294214b471a93352a393bee72a8b26a65f21bc72ace5510ee36744334e559caa4cbc43393cd11023bec3ec91409cab4cbc4338e5526364f348bc83f111024ccc77d8f8519f23b8c2a387d71d2a383ca4d4e959e9e3a54a578f9d1b92372c7f854cf90ce533c6ce8876a65f4cbc9c987cb0fb244ac6ff88671b3a21dc8b59233284144ae98d8866a65f4e4c3ec87cb1e9e3e148b591f110da465c6798f33265e219a9c9d39310da44ac4335393a7263ddc66b88671b3a21dca728f4f1f0a33ca997d32f20b549e693c8e62aaa349e4aa8551da4f2547272ad32f1ca945e69979178a2574cbc895516fa65e45baa10d1f110d94e4e9979393284149e69978ae499f320cca784d9da79a36743ec8efa9b3b4cbc98d91791b3a21ac3ca850f19f136766ce916b279a3e1493c8ee92b66465c997931b22f251dc74d886522e2396488b888123fa3bec7fd946129ea33cc3e088791e9e45043cb8787105220cc02f81df1e3645348d190c724e6404c9c885e91ad642028b8cd9d1f0a4cbc8b88e9b10ca4c6c8bc949f1b2245ac93c8c6d1dd2465c79995b314e23f1c436913b19e63d3cab9907d210e16e48238f2f21ea15242a28cf71f8256f4a5a87d71c8a21bc9ba92e52b963c6c832929728ca473c82a812b2a6241448a65087a79a219498d907d10da146c287908728ba46343eb90ad1bc221bc78d927d0f2e4942843c59d1df544ee43693cd263645e489d905b26ea421c2a451719b3a45ac9e68f85232e3ccc997931b22f245c48c7886d247a44ec82d9375210f421c2ce8efaa31f36748b58f85232e4cbc98d9179222e47f491e51719b3a45ac7c29197265e4c6c8bc9171222e48f48fed13b23fa463c97f9300a2e3411c3eb931b0b723ccc7c2917910da161467b886f253a48f4440913b22e24dd47a39300a4a34944989883e9b3b4f343e594f0a79b4f346ce886f254621dc9ab886b238a21ac8f28879052a450c77e88810f2a35b46d4851328c14d5e951887726ae367443793cd1c96479443c91c5218a08b414a932529764af473a51c5a6ae4712725ce4b26ae3b543ec932f254621dc862925d10f24c6c6ce91791f0a1e4c8df8dab2b7a55644408ffb0f8155664378f312ab1392e725932f1866497443c8a9f26364a8c5cc887726ae29c47f491bd1dd23e14a3b923729ea22048e594e09fd34d5c9518877218a3e1493c4e4ba6ae4f347258fe90fb24e6c66e8e4324ba21e46ce886f0a0e4b9c69e9357279a392c76a8fe90fb21a3498d94f711023a5c1c891cd28061ef266ed3571b3a21bc9e68e4b1daa497443c931b19ba463cacc94f71c72141c713932725d956669ab95991b3a21bc440839127d933769e68d9d2636497443c8cdd10de392c9ab8fe91daa3c6ca33906b0fb221b48b294f711023a5c1c8929520a6471c9c554678fb2519c4379229245a219473492b724fa4bb4ae595bd27f253f48c79298a4bb4c6c9ab92a310ee43141168295257a367443793cd24ba48949e894bb1daa565428d851727a62194abe805f27c246f46a69034ab2b4d5c9518877279a0a54862822d257a4894a5d8fe90fb24e6a92ec29526ae4a8c43b90c51b3a21bc9e683e924ba21948de8ee900be468c78d93e12b2a443428d87d927354f469518877045a0a549ab90c505a24af49e692250d9e1d34a5d93d10a2e219489b914ca7a34bb49e895c52ae14af67a78cdd05a14a8e6ce886f265e4c6c1f893571e5e4e8c28c92a310da3ddcacc91c3257a3d3c440906329ca365c99988350b694a8e7c283f10a8e4c6c951922f1e9e3b2c90c91bea45f0fc42a3916b245e378ca0a87b8a547367443783f10a8e3cbc28c93572546526c9a18f4f0ba2480a9a1cd9d10de0fc49ab931b2546151c797851927464cbc9e6949b26863d3c9998ecb1102486477e85b5052a476c43c5327ab7a4fe29abd32f0f964d5c3e5932710d64e9c43b91872a2221949928cfb29a9461e6ce886f230e412c799932710d64e9c43b87cb26364f3444083911e0e4bbc7a782c7059652eca6a930f1c324b6a977cd9d10de461c7c2922ea0971f2c82553a78f961b8c8254d9d9b3a1f2c99793a69b3b3e146ce93cd25de21ac28792a72a823b42977d32f25de451c8cd8e1123de3d442f68f809c234bbc7a7922f279a3844776851b24fa0654942916b232e3ccc99792dd1f7a4bbc776928522d6465c28c932f1caa4b748e58881101e4c02776d2ef250a45ac99792dd228e3bb48a795bf105a21b48e59576a3374bbc7a7928522d649e474d8865232e3ccc6ce932f245e4b748cd8f95228e537ca9c8eed229e15142a48f2f105a21b41f188771fca4fac992928125d21ee46da91f9110954e68b59285279a146495b81952a72472c440880f0f724a046f18f7b1dd221da6ced2ef1e9e48bc74d88651b3a1e5443552efa5de38b470893cd1d36219441c879329d234dc80c94e510ed4bbe94292ef11024cbc8b591f110da33dc89592851c5a20dca74916b23e221b42c191971e6646343eb90aca5df4cbc97788372756146482352ef901e21143ea93ab9caa4eaa708d285279a38444358e2d25de4e3c1dc907d224a4b74997916b28ee45e48cb93e926014e3e73492851c2221ac716938f20da) (q (ReplayFast.packedGroup 2 0x1e1c999532fa65e219c6ce8877279a4c6c7bb91c31e9e4e8c99995cd29ca33e46c992729cab22043e587d91caa21b48b591f09cab31b49978e551df6274443390db1d9a43c49e68c991f9a533c7c287d51b3a2e5c43b931b11023edc7988c330f961f64538948722d60fc48b790d510d62a7c8f891972b5a) (ReplayFast.packedGroup 1 0xf8529e24f344334f858fae3e1472a87d510ce4c6c6ce887707e24cbc436916f25e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12002010000000000112102000000000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12002010000000000112102000000000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12002010000000000112102000000000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 169, 176, 181, 184, 188, 232, 241, 253, 256] 0x12002010000000000112102000000000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
