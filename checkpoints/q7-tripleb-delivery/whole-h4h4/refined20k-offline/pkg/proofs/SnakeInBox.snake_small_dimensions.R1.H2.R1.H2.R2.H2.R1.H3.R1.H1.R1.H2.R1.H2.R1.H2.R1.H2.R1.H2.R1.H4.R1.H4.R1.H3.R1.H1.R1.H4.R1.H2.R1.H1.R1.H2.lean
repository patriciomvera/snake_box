import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xc214427849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16224446889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0xb215422815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb355f2bc)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c457831)) (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x117195) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1642b817) (leaf 0x12581a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc214426811) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d459893)) (.fork (leaf 0xe615c29813) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe214427811) (leaf 0x11f88e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca29451825) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c2a853) (leaf 0x120890))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722dc598a7)) (.fork (leaf 0xb215c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xea15429845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1422744a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e88c)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1a214427849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0xea1742a845) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622b448831)) (.fork (leaf 0xe615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842f821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c2a853) (leaf 0xc8589310))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1762d459833)) (.fork (leaf 0xe616c29813) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xc214426849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be36c4f89b)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722dc59837)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0xea1742c855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18628c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe214427849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0xea1642a815) (leaf 0x123816))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0xb615429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f87d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53897)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc56831)) (.fork (leaf 0xe214426811) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16a2944a835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x73066)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe616c29843) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a214427811) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0xe616c2b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e841) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c678cb)) (leaf 0x1d62bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d88a)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822c457891)) (.fork (leaf 0xae15429813) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722dc59897)) (.fork (leaf 0xee1642b853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb9d6c236)) (leaf 0x1622bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc2d7e23c)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc214427811) (leaf 0x11f80e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e895) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xea15422815) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f861) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c668cb)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2444788b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae15429843) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642a819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101f7)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb8d6a236)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f470881)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0xe214426849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744681d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2e45a895)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x6a054)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0xe615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0xb615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc53897)) (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xea1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d241f6440d907e2b5217ccacd06660be2204c2f91599101e2d58ad488070e641c9820c871f0e8c1c7440195962a4443743f5831614421f3c23b05f10f9617c8b3d05e50f0e242848104210f0624185cd08e90efe5388ad4877702541828114877317542d343b7936226e457043b5886610d4106438f873a08321c6cacb0baa029c14b438b812e2b3a1c4c143028a08421c3c431085e0832150cacb05422c9c14e438586c60f2a1c1c423083e08321c0c4c70116044204bc4c7012e04421bfc427084a08321bec3f707fa08421adcf7b1f150b161628dd886b30b146eb4357858a37521aac2c51ba50d4e1628dd084c7098c677435184c633b21a7c26319d50d2e1318ce88693098c673426d84da33821a3c26d19bd0d161368cdc868709b466d433f84da3362137c26f19850cee1378cc0864f09bc65f432584de32f218ec26f19750c4e0058cb2861f0b1c62e430d858e316a183c2c718b10bfe1638c5685fb068c61d42b5856a30aa173c2b518510aee15d8c1c85930aec60d4275981a0b2413a8bfe85c30b245fd40b1958602c216dc6dd11610b66216820c85af15a416ac37907d10b363a5874d15c102ce059820c858b37340008dce8567022c04042a393be27841074291882e12041b5847884e330cc61a809981322b3a057c6b3015e2b2a137ccb7044a32e2136ccd519ae06363bd8acb031a2b4a0dbccf119e606dc564426399c608a467241bd9946328458d8c78823b0474646400b80163274646826300160a541638c9d037a313462e8c6f00160b1c0d18c9d037a327c6428c8718f231ac62d82cd1895098e6308b1718c506f66468c4316163112005c2d5037a0b1c62f829518a20b1462082b5186209bc136827105220a8c131800b1f123e1c5e0400b80162f3a131c26317b90a8e1518be685230a445fa427184e23012136c26d182909be1598c22837b0b1c14a81a3056a0aec6398c7518c631746268c4f188a30f46158c1d05ae09d41378bfd17fe2fe45f681bd17d50b5e606872518110b561638295034632246458c79059631bc62e8c4f059b30ec6198b0318690b2e63c8c611626318a164c2c917d208545f542c984de2fb2163cc53044e315214ac1a3058a30fa0d1c2c705920a5413a826f181e30446048bfd17fe2fe45f681a317d50b2615d8c1e858f0ad461642c5858a0aec1598c20858b0ad461742bb982e000c60c42b5984a085c61342b384da0a54609426d84e209b46014271852209c45f9429185460a445f242a385460acc7c38f85177d0ace0058bcc8547098c5ed429584da09d4600426d84e209b45f84271852209c45f1429185220a547c28f8317790a560058bca8523098c5ec427584da09bc5f7426d84e209b45f0427184e209d47c18f81177509d60058bc884e3098c5eb426f84da2f7c13782711efe3df45db427180162f12137c26317a509b6136826f1f023dfc5dc426f80162f1a136cbd504c72b0c5e8400b957e2f0a004c00916de002a130c00916da002a12cc00916d6002a12bc00916d2002a115c00916c2002a003c0091686002a002c00515e2001a114c00515de001a113c00515da001a001c00515d6001a000c00115d2000a112c00115ce000a10bc00115ca000a10ac00115c6000a109cac515822b72108cac3157e2b6a107cac1158a2b62106cabf15862b5a105c00b157a0022104c00b15760022103c00b15720022102c00b156e0022101caab00150806554800a83ff2a9c00541fd9542002a0f6ca99001507ae4e7800a83d3273400541e79396002a0f2c919000d078e47d800a83b723e400541d98f0a001a0eac781000d07363bf800683971adc00341c58d1a000a0e1c68b000506f632580028347192400141a1800e190c002419f800e1904002419d800e18fc002419b800618f40004199800618ec0004197800618e40004195800618dc0004193800618d40004191800618cc000418f801218c4005417f801218bc005417b801218ac005416b801218a400541698012189c00541678012189400541658012188c00541638c3a00220b0c61b0011057e30b8008827f17b4004413b8b02002209bc4e9001104ce1c7800482630e34002412f87160012096c389000904ae1c38004823f0e14002410d87060012083c381000904161bf800482070df4002410186b6000207fc359000103f61aa800081f70d4c00040f786a2000207ac34f000103c61a5800881df0d2400440e7868e0022071c345001103260d08004818f067c00240c5833a0012061c19b000903060cc8004817f065c00240bd832a001205dc193000902e60c88004816f063c00240b382d20002043c165000102160b1800080ff057c000407d8192001203dc0c7000901e6062800480ef030c002407581820012038c0bf000901be05e800480db02ec002406b81720012034c0b70009019e03f800080cb01ec000406380f20002030c0750001017e038800480bb01bc002405b80da001202cc06b00090126033800480630194002402f80c60012016c061000900ae02f8004805300c40004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1852386c8ab15991c1e4538acc8d7b089c35e40b1815e02c21aec00106b91a16001868482db08940b6444988922b3a226c44d159d113e2278ace88a7114c56744eb845613aa228c451159d1c0610b80808df708540194391800a0e4237ac51315a51bce28d8ad28a33146456945178a2e2b4a0fcc1f915911bbe0f98ac880e7000c03941ef83de2b220fbc1f715911bb6112875c85370a6c565429d853a2b2a14cc29915950d36003834c853f0a7c56546eb93e62b42374c9f515a11b9e4fb8ad08da7098455646cf94e22b52366ca6b15a91b264568acc8d7727b456846b994e62b5235bca6f15a91a565368ad48b5316a456a469385ea2b3217bc2f715990f961f28acc8c43085c349452591522b3228fc8a515990c9e00486208577147c2928ade81ab0c9c06a8cab195a328c65081bd029632346488c7d05760c1e63086e118c503561838c8d0d6e1a5406a82bb18fe319417f863104e20b9c164864705c22fdc57b8bf88d6f0c1c646869518f231f415d80d598c2035463146b584760cb417d46b3959a229c5cc88aa83e307c456446a5874e0eb4106426d95a6177c569818b04d91a864c98ba713311a7e02e82108d3b287c5d48a168c8f191c6054307860e325231dc63b1e9d1a6e31d8f4c8d2b0c1c64b427184e230da318c631188d1a46020805f07991a3e56580ad06720a5a346c0eb048e1a0a345cf291e5615e456946898aea158c56f46879c7a0ffc71f4683842e108c31746819aea220c6bb467f8796047c1e6467d903e08dc1098005042119ee6d983311b6119e66c18d851aea35dc6b48b411ac119ce4378aca8ccb0444587810e8cc723a445246298002105c31446618dba229232fc3790a35196e0c585188caf0f4c57a83ce8ca703a430582fa8ca32b542238ae114f229ba327c39509b6186a326ca4703d6285a1dcc3b915a9192e08c8af5022919262ef82968a2b2b340da830305ed100656586b1080111b62b981ab0a950cc64768acd066223cc565440b959a0c24178425d84be097410643138d621cb2186c46d15a90bf65648179062a07c2165c76915920c5401b81f0858f19d433b83ee852b1eb43d7820e84df1454569426d8aee1862131c2150ca1068e3d487a1041d05e60bc8ac8823b120c23f8ade81e738f42058e3e80171924325826304da0ad4669826f061a0bf400581a3052a0b1c6598ca1196a3184165811d18c2328461980f2823b30ec627811d18c6328c38f8c44823b31746258c5b18e2321408e8c9885fb0bf46358313037a3202186c313037a0c346428c9b001632d2325c1b719f919266878d00867706dc67d42b5867619241838c9b056a0c34643464999620c1c64a8c8d195e328c58e8ca0860f0ad46418c8105960aee13a8c66856b09d417e8c6c84eb0c1c324864b056a0aec32382748c9709c461c46498c623122323cc090cee301a322cdbf000e3702321cdf9000a37ea320ce071276382231fcec109c23b0a31ecac91e3e1574790463b95a23d2c2df8f488c733dac1308f6c861f3dcc0048f74861b0bf4638830f0c620a5462642fd861a18e413882fc8c7318c462541b799e206dc56687b119e518de6f68ad306f637aa31ac093159d0a5e14b8aca8c672b5421e841114d518c662180af188918be04680808c5b2b3c20b836308a518ae56a8a7114e6259c21e462986e60e9c1ae45239e06148c78242b184722b7a157cacb053e0a5c052821105620abc56f45819596177c2c0857f959615fc313c0a50421160656581830b010b6621482d88c4b28645cd8a208c4716fc56845ad8b5a2b5230fc6dd0c3b23a4396461b86fa0844026840e8c330de42884617959206d42aa81f28c2727544eb820e8c23014c1f445bf950216fc56a460f8e62072c2fdc73d042517be11e823f041917b61c4803f022517ae2a6855115bd17a645d88bf1592010c08945e7960a0a0a2edcac903562b240bb821b03ed173615381770509172e08d8043159117261c48211007e046a2e3c5c105560a02101c23f010107ae4978935041d078e0f581e304062b822d7c0d701b6083227dc4fd09f608322ccc54f0aa62b7a2cbc4e107e5072e39881cb0e59164e1be83cc8b0727bc5684581854e0a7a2bfc297053a02ec2bec2a9042115c604a81108adb285c4ec8ad08acb28ac4928a188ac309fc57f82828a932b3419981a707c9150e0fa8b2b03dd14fe28d8b250a2911762eb845c882325a420845359246083a298c9671246265228ec6c51339143e36589691329142e4028b771005140e4df85028a1334ac6a045079aea0ab46bb450596f21cda223ca89088d0bc61788acc8a0723d455a42579e66095c79a449b934a126a27fcb3b05e1121e74684871d1d13ce20c85aa89d3398473a44e79d9a08ac76744e5948e288a237cf5508dd133e5ac85ae893f21dc565449b923a10da12cc2591ebd11be12c8f5c88db16c459c85a688d711ac39942f3959a0bcc59b82ee88d72ddc39a44698ad20fba233c6bf0d2511962de82410b59117e2de85ac88bb09042d942599eb209647ad445b934a1b144e0845688b32124423820e88af249c4cb44558e5a2e143974447951e2b8221ec8451086083a21dcacb10ee2e9443844378d8a26f44cb4435950e2a34570443385e62b32177c2ef159910be28b8b4b0a31104e47488a88823259c107440f87e2) (ReplayFast.packedGroup 6 0x2b7a435cd531ad11c6643f871883ab160c0ea86e68cab2b341778b2b0d25076632a8262839b07640e6871a90d31cdc5c0873090cf1cec354873290cb2b5412485bd0b512186356862090bf1eac2058ac886032b34180832307c9217606c80dd04190d9e1b38ace90b3155442bc0430795215614d8b230539213e107881504c521362e985e10d99212e4ef82a3052a098a400c255100120d605781210e59056e0ae815b15bd20963d381b50a3d208e353873b0e71205e32c8262902b1e8c3cf820e902706c41064811815e02b4396480f89ae034c259480d86560bea405c0370ae113e64f18ad509f22b4a404c0d90fa51f0e21680d90f85201e3d28a47142d201656582a9014a0a6a3b6cad10dce1ba4485876d0425079637481e50b05200e48487149003037c3e247f18bae179436647ef860a037c11d82fa8fd729fc34a47e79592087c02081f28fcb2c1422847bf8b7a1efc34a4571862a15c23f1c36306b91f8601b80dd03521bea3efc37706b91f7656a85bd08ca16b44208aca88cb119456a47db91ce2b2a3e9c315011204423e8c21b043e0f0a3e7c1a7035a147a18fc309063e1c323e6c4f709ea08323e5c1ef165207c23e4c21b043e08423e3c9451292160a3e2c32b0612069c17d453f8a7e2b4a3e1c0ab0f83022410147bf8b7e2b423decac9062a1eee0b981f08f732b2433f83cd03e201740b782108f6f1b5431047b5875e0ec410647b3812a2b3a3d8c9db13ba083a3cec93913251e6e0b9827c899313245674799959a1e8c372851e8f2f046458081128f2b2b4c2ef8763831214423b0c09102291d7e7738ef686ab3b7475c83548ebb3a4c752475b9cd239f23acce431cb10b9e1738e2c8c8b386471646418c8a19023abcd7b1b2119f66bd8d968bdb17b46b246479a9e359231bcd4f1ad50d261a48d4086a7341468e41b7836e345a1a1cd051a2d0b9e31b82e706860d4c6f146378c6e386a173c64705ce1d846d446478c7a1d7c6c9463d8c721d746be46398bda1d6c6b345ed8bda1d646a845ed86921d5c6a14349867e0d24696433f836e0cfc68c42b3842e004c1bf82b2836f0c740db8d0689c7007400d80d30bd900ce007800d042a014c20180328103085c06b808b04a60202233c819045e19f21a3c9650d32085c41c86ad08cd02d627180b484eb09d41a342c984ea3244164863d19510c7613a831d0c72324a31dc6470c75095e12b87628f27191c3b147919dfe3c423c7cf011e1d1e3677f8f0e8f173b8c77947899dc63bc23c3ceb106b11e167448ea08f073a2c74f47819d123a7a3bfce611ced1df671c8e4e8ef738ec72747779c7639423bac34f1c490b166ce82c48ee7367c16247719ae6361a3b7cd711b0d1dae6b98d888ed335246ad400b801634e21a8c00b1a6d0d1e648831c84eb0d1c13a8c68868f319463f430f9ec60c3a19dcf631ecd035606a8d2085c3035468f400b81aa002c69142b585c2342206ac76906760d441a380d5056a33423b4c2e11a191d961708d0a861f3d9418742599eae096231dcf470c751d8e7a2863a8d373d0c34d467b9e821a6a12bcf1d04ad191e78d82568c873c64323463f9e2e191a318cf150c610d6675f835886af3af41ab44e79d76139c31f8ec689cf139c769434f9bd20d3a1a5cde706950d166f283448c8337841a1463786a619043218ddf0c6e37ba321c6431bf919063208e0a858b36bc16243259b5a0c9217fcdab05fd19166d382e686a71d841a986451b4a19ec6da46458c8a370a3b0cd8f0ebf35e43aecd630eb735343accd3f0eaf34a41a4cd15067f06dc681431d994e0b220dbc63d036e0d2419f8cc9194a0c720dbc1b719e918f6647863998ca31ea138cbf904e10d6e5fb8270861f0d6c18786391ee10c3e1878f7886b70d6c31e86391edd18f61878f7684af095c798863d1e4d095e12b8f3a8c8f191c797863d1e49191e12b8f388c6318c4796863d1e4518c612b8f3686b30d6431f8eca86b3139c76b435786ae18fc764435789ce3b521aac3550c7e3b121aac4e71da10d3e1a783550c6e37da1aac6431c090d3e3208e1286970d2c1a786371be90d3e3218e02869719047084345868a0d2c31b8df28697190c70043458c82383a1a1c343068a18dc6f843458c8637fa1a1c6411c190b1616283430cf636f21a1c6451b950c961ac83250cf636ea192c6451b910bfe1ab82ff0cf636e217fc6451b8d0b9e1aa82e70cf636da173c6451b890b86170834f01aa33341a242e1836e33e2164c2c906960d0c1928cca859306dc67b427185fe18c413882e705920b843234755959e3ad42648eb683a307440e980c50b251d4e56681b508151d4610b808901011d3656688e90cc11d2e53f8ad08e5f2b4c2e9865e8e5315e450f40a7842e033405380808e4b198456645e7854e05dc2f385cc8a372b4c52483790a35080e10b82028e47085c045841b010100260048ab48a070024281433d86620cf2390cacd060a0f9a38fc819045e328c65087490cfa054a317c477169611e2070c0e1042e02a420d82470c5d1c76035807b08e916c623d8b0908e90bd64ca8b8d133507d656682f1165a0bd20f9cac903e62c7c0fa45ab95aa16c459e85aa8197089c06545a78b4e2b52288c51115a51c6e43a8aca8e3321cc565471790e22b2a225c44b159d1c5600089048c2b27c4568426184c2))) (q (ReplayFast.packedGroup 6 0x12ec06e880a9543256c4af820e8d5f257c3578620953f10941b1839311692a760e4800d074600e453a4a9b80720f2a54ccacd041e1164371851e952f051c0a482bb07112a5636e8a928cf3361433c8d5f1ad10bde1cb82d685df0bdc58882ee952725744dd86a0951708ec2e34a8387de2d1c1f64a818b82113a3efc4ef0fbd29e61b183d494eb08342d786fa84eb09d444a82128a5314a456f4a7182e607ea209c413159929be56483090ddd0f3e1e78b45079908d602c805d021d08c6118823515bd29b606680cf04191a4633f8691042129ae4db8eec946f0de42d848bd959206c451a46d3917a28dc36947b38f662922533c531132a24a422c4a65812a2b3a531c365042129665a2844e94af23ac5698a538312227a527cad30ad61442526cad30ad61462295c52b15a5292e37286e3041d2926264844e8d7705e435d4a4388ee2d1c23a417582ea185251fcacf08a62c042264a3d959e131c04a844e9477239c3394a398992265251acac90aaa28c2519c8eb000608424fec9fd159928c602181f08b270e5c2c94a2d830e1442188c1550622043a401c9db1005289e565829f160e0a6a50ec173062a09f2508c6d1134a2652507c4c710b1200e4918802940b264c3ce8a04941b08c411a811c941724e4502c93708b1232e568820f0f62232a501c41114e927f6472879893f32a4456989b5159527de56789f5889e114c0468363041927ce049844e8f37010c2ac83ca8b7f29fc2df80950f3527c636b886093df0444038811293db105406f84d3119908de6928d27045e08dc10849e989be1f9605684708c5b105c1b187e50c5917ee39d85fa93c707c405f86ee93bb1cc45bf873493b326944cb49d184fa030414049cf86ca0f4a4e6c6750e61272e0a3814915bd05c60b8817d02d9272620b83770fc527160998210938724c43aa49c1836607c2467c1bd063a233c6464787959e11245ab844a8eeb2b3c20c87658b7a112a3aac9bd0dba264a359c4c909c212644cd44138dba104a345cacd0da21aca31dc68b0c750d6e3aa878686ab0d6c3aa83548c631a2c31844e78eaa139a138c2710ec919064398640868b21cc1a2434b90e60d2a173c8730ee90ad613882b481ab09c406a4047808e09c443982e68bdb09c402385ec8c7309c40238638836f011c13881b68c7b011c138863d1b210d26138804706910cfe1388047067d0c761388047063906f6138804703791da600587688f271a2c3c942578d16095a321c68b0c8518fe345863e8f170d6c3c5478986b61e221abc75506ad0d663aa8eb306b126e61ad8ede936f0d6c77049ab93561b4a4dac18902d926be566832d0e4126b636b8969132526a610682d906ee11c20dfc8bb12e106ee0dd81bf0419198e3318acc93232b4c0c5829e93072b3417b8b1908111b0636087a904c5205e36087a9102d26060e381c9041919363d5864c92ff141c6c1497d944a28a4570460f834219ac307497b89c226ec4bcc37908e125d65648309036a07c24b8c8e90f4a22c21bdc37b15a5045608b8af302291226244896b825608424b1c0390221256619888ef053912366ba82c31aed1226244848d15bd255e1fe803f07a11ca63948ad292a32b5441f8a910d99253e42685df129320fc565493f959a0c140fa493d99461d0c65049359e0623ac7824933959a0cb40688692925f274c35c492d959a0c240da8408924b246c1e64921862a044248dc3f907f62b7a48cc9b7133924461be836f07e5243e04a8ace921b023c15482849217010c26385709203096433d846f12011c5e38b8b9d0ce52426305851e920b14b456948ff8dc21b143cb435189c226f41f442e194562882005c27106a20b84689890311fe002a170c2e10015240e1118cfe86b73b6427c8eda84e333140bc8cc6808f2b241ad804704e124067b4830e91ff0ad406a48fd8dae1aac310488d959a0344199888c91f703440d9805291f306d447bc5690a9523ce06d8309006e0442478cad306f223b62b48510809706cc4604035809600d437d48eb94062804109457b8af615ac50d48e38986132c56f48e1899212ec17a4549959a03442a448df9016224246ec0af0d6211d246cc20f0346235246bc4e1137611ea46ac6db0cde098a469c371090216c2467cca302963282466c4bb0965232e484858291930de4269847a918f1b5c36d820e80a7014c46048c393a629d2460c0370df50576261815d02291d0654885e108f51c6656586a70e311cfe39f874115c119b6109866d0c1d22fe39d86a70e6522e62b5854a916b0dd41ae48b380761bea3a3c09f01051d163a3874515c1101620282108737027404142c987420e6c12842759aea221c6bb41bd84ea06f416448af81221f22456ce471157387471848a9822a044438e80490421229e7818a031e09229608a80490221088e69282231a4d123e746848f1d1d227e569826f1692146244ecee91df1226e692881f1a4d225e6a58d52912b35d44448d7691270554108425386ee1442128c25104a60832448c245048e0832050c0a1019522365668309034e10ca43dcd251032349a2f1c5e315a521de43d887690f321e4569488599463284441c15302b20842440c6ed041d21e61bb853e90ef220457048759d0a3a6a041c0830e0121ce6ed83671bb921c602a87e08a932b34184854890df21fc109486d866a) (q (ReplayFast.packedGroup 6 0x18945b58ac9100e2b340cc819b0c9a259c0ca8bc30cea26f44ef862516d606640cd864d148e201c4b38bad0d8a26744d281eb159e2eec1ca83ca83d707ac4d286c50cea26f4000891305922b241d084ad095e2cda164c67f079a2efc11485fb0e720cc44778acb15922b3418182c883d725540f583ff07912f0e5988aa9061229bc4f789e30f2e016c1088bc114562b424a1c67516d6277c0cc8a4712aa07ac38a894317852f1e567821107860d942284bc58d8a26944ce4bc38cea291c4aa839507fe0f4a5e0c36507ee0f225dfc3fd04212ef631186b8977719d44b3819903d60dec48b8ad3090a10545dc8acb11de2ad426b80a308f12ee62ef8bb7814a11d2164cac9159a1bbc4f1898305921a425d6c9df0c4a2dac5648807159a06640cd864d0612037c4f78ac906121bbc4f18bad14562b425d6c3950d210dae0cb89e115590d7620b836b06b92eae52381a314452ea62638ace915f02e405b81f68e5f114c2278365115d16d62da85b9043902f656983790e5e02f42884ba78b720982556ca471559107620e8ace9747138446b806f1555019e566879f0e99018e031806708e101be23d806f08e12e762e985e10d9d2e6625b841509652036181880c972f2b240218974972b1b0c45d88b09727275c57148979b0619e434088969723188c53f827c971f14ac48282109713131c5674a33920a28ca202c5bb04c103ce71e8e3f01e610125c3c005042528ce2958a32970b01c44dc4b7f811e046a5becacb065a0a7405d829696f72b4c476856916f302f437940a1811e0282476c8ed15a50aae569818b149d0a9615582a515bd2dc649c8b70944f2b2c1538183144d1ca62b4872895f70fcc57d83ee96ef20dc41c820e96eb15dc5b9c05707d10fd61fa8ad296e31b6c58e4b6f8af214bc50f43f58aee0fd25b6cb230d992dae2ae8ac890e7368c18c8da081ab21cc06a8b331a35035606a8d32966734946938b331a252da672a8e53083a2b3a5b1c7b111012d8618180e9036a1ad25afc623089d1d263a4874f0425161631185850d9d2d7611e84f113692d6e5668b598f4a2ac25aac095062a09f459a827a969f00bc01581f896931efc51cc9d315a1130625d8a3885e70cc417d82f304761f6a25ac4b3098212d456f41078206041c2284133826604b42284a4989922924095844a968b0244087807b08a12d0e56a8a770cb90fd656985d507e92d0649481d880a706e40294665898e010c3324b3f94da0aca36ac6d50db2083a10ec221043a2b7a59dc2110afa024c59cc071157e2b0406542239a020d4c5648d2f1a62088c689834289ff2b3427f8432966f2b34181889105e12cc6370841113252cb60d187fc901b08ec4064b2b959a0c142d782f096532c8c2708b5b15512c9604a827c964710745674b21959a0c1406f82f0960b0a0c5828284963b25744dd8992963735d415f8d7696332b3c2288b0508a52c5e1fe8acf07860df40498450962b170c13042f789c20bda575c4e113760f0c3174771926e24e421e476b8ee21dac6ba8d771ada35845a08d5e953f2b4453f8582947b24e450c49b784920bea4c8c011002e0b641b984d308e1249656a8695174a1ae23c5c6d50db20a8a3c4cc8d060e06f22f5c5eb12490d661ac878a868b0d643c442ff85fe0d12439c0d51a691e2e4db878a869f26dc777434b869621cc1a78e26925f0d2c71140ed86963882075c0eb01d915e62bc8ad286330c64564492b8c262baa0f5c19b13be07ac1b38714837f1b0c0df49218c1a0c1406f81c1101900265228008916b188c51e45e395222b2c2f189908cbb24bc56a460f833e183a029c0cf00a5196632c865d12422b2242fcad306f215e428848178f4a217a400c60b1001196e56985d50cb50ace00682b2874f0e9c45a43499256205a028c051069127c627a8a9e873b0e7427789c89007257c4f8452992ce200a289cf031e0a148c29442ef85de2b32025c0db0095041656981050262144a1a9c27106a52c4e20a84d306f211e2588c41708f9232620a88c8961f089410647178e2e2b2a585c939126e083a584c93905452c1e54886b6960713bc278820c960320cc34a4aff902a22c257bcad509f616a257ac4ed15a522d627788b486af3ab41ab4af18cea1ff2577c0550df52bb62ad826095d7083c0d1877910522b8a574cad512722b9e15186cc81db03b41064ae581be046a571c7670dd9205e33788168d8319bc3604add84922b6e1828280822f045c588810e95b3136c2594ad78c2618921adc35b0f112b1e1bc8ad2958b2b3447289390f4a20f21a4c0cf0352230219fc33f069214241118d129587155448d83ce958301a403682809373023c32544e79d2e26e475484e6907b20f428f49fb93f63c1242ac85515952afe03b807d050101c60388079050120f641e883b041d0286010801f003215f40504abd926226f44c9475d9c7a2d5471f43558eba0d5255dc419159d2ae649b8294956f10645674535925214d255ac9bd0e592ace56481f915f207da558cacd0a3e2e1c364482b9542083c49b89928d971b2c34c882b0d5d2abe0d781b304192ab60d18a16955704bc1084a4d95a615ac28b8b4b1499233e63c88ce9553266c5c4899291eb0a8c49b8714801323d400440a1871202822bec2a70af92a9e0218315021d2a962de85b2821b144408685189547) (ReplayFast.packedGroup 6 0x1bc1be4405862e10121e9c3d315f20f42194c3030492185214ccacb015a2b2c152832905310bb678182ed1e09224e0a78892806700e40194beb885612fc06f84b2968300e437d46698cd22d025f4c8e90cc62e7c2924047808e1a1c3ac4be781be1b8455e4be5924e288a5f1c42b097e203a5efc8430ddb1de43764bc391ca22c25ddc243107e0bc41818acc915b38a470a868711592e4e3d08779172518561998652891f190c30a448b891e0844746848b1d1d2e0668083068cdb22fc33648199032207c1094b5d82e62d722f2c5e50baa1ae25b4cd75058635da420c5fb0c1e19ac5c0873682db05cc0b6430d88560c3233dc67113b90cfe33d846e860f2104183833e8eb32da43ac477f96d21dfa274cb6909d1011e1838841008d17b618388410bd918e618388410c7106de18381b68c7b0c1c420863c837b0c1c0de4509908214223b4c8410ed1002e420800b1a92357212ccbbb04b111be5dd846e965b2da472e4b179082351a55dc8411a8927265b48e5e8a0b1414399487d8cde2cb2437c87d10dd240601d803291431b4445847db897e216230acbbb04ae24022dfc5071abd0a0e56481771566031414142e385c609043ed851e85db2e3c11388ea859f188c5f08786820306344784069859e0bb41718ad100d2040430a893b127224dc4e98459159e27242d782250822253c2df8acf083216f42d945bf8d2a16fc56448578086043a30acad50ba6169c20c8ace8b0b05e430a8bb30d750ba65f08b908203040417482ed00d20e5c47b85551591040656882e305da01a417482cf01ae04042d7840313922b3a1afcb6b0ddd05f61e18ace820304040b98ac8820328c431289d315aa174c55d85a680d32b4406d80d705c60b3c17484f90f9a2f0c56a88a101b6035c3e68ad509f2040407e806912d2212434a8623159e0254263844a80d303f407f800101b6035c3e68ad5178613e456882cf05d20a5442b806900862b22034c0ff01fa2b3c263810109f2249c1e58b6b07a22b5458b895d159e249c4ab8001127211642c283cb16d60de40be83c306be01a45214b1795aa0de44a7817d162d215e5e98a1915922dac5c48856914316bc112808517be2f845c88a3111422862518cb6b14622b225f0c095159d2f7e56a8939126e104422c8695159e02545c845858bc2161404a878680d301a422842ab8bbe0aaa5eec767153d2f6e4de8931132d19f633e82fe96032b5453f8b00914322843d784110d292f665a683c897af13844dd847286bf08441be835f07a12f5620e845097a728ac4e98a1897a31adc5da8b6c979f26f44e64bcd819208425e5c07b00ba2aaa2c0c12f0b010c9e26e8326979303141424bc389e213bc2d7417d93c62f043d28b6f02fa1bd2170c9d305c12f0606380c303f105f605c80b703f105be0be816f02d916662cc89e2977f174c2ef894915a91d763ae8e2897772b4c7a885e11ea519e66b7867892ff205447488b085870b0c15f8210908334ec1218d3c84972b2c6b08d6d12fd090e1258acd1082090c56542638e621bf41314bad80b608425d0c04107fa0f3a5abc0410b252c365358efa9537131c54d48138372204a556c5e713811916322875b8eae12ba040c0ab083602021aac75b06a927062be821101260a124aac479161a11ea4a1c32d01a224b2467c31512191c561078aa10e290c76183831d119d24f60768e3488cb175c20c85bd080e2d9c2324917815611c2489c82f1062083a15cc37d0572246a18ec93d063921ce0bc8a3490c7182c590484d95a61f341bc8a2c900f1eb437647ff82f2160a3f2cac9006e27023b9c5df0fc91a361bc85df13d1193624280a30c5d0f9e056864086d70bfc6bf8d9483d707ac1b58807155a2b341f389690c990f9e0f58aad0dae0f9a326c0df0c9916962d2859d05e10f9e5238a170f5207ac1f38acb155a201c346843d12d22b3456483091712010c088809911f91bde20b820c8d1b26f45238a170f5207ac1f38acb087a2ab44b4899d0d5623bc47e86f70cea1ce21f3c1eb155a25a45238a170f562b24403836b0ee6231c32683e703d626f41b58a47142e1ea44038acd0d190f9e4b489bd0cea2b3418183e709fe0cc425484a5156a20440e187f108e20de4569477383d62ab44b48807159a1dcc37080e915791dce4038acd065a291c50b87ab07ce2b22326c8c7157919062388b5708e50f9e566830307cd140e48986cc88a70f0c46984770146084203bc44b00ee114a17fc87305fd12be4398640864b21cc19242c990e61dca162c8730589011e439804683d7066c0ca89df100e2b344de8625033219340f582c90d1a2b241848b6b095e278c537850313be18945158ad08d1b037c5984503959a0c245b58ba9022627bc02d821117822b3a257c04315910e8625284a908e10b260578675137a2b24566896713be00045238aa90d8a2f14567899d0992269c4a1837b122e2b4c20a83a1059200ec3ff85e10ba612bc35c84850c46024c22744af8d8a02bc5b58ac9159a178442685d30bbe140c1258acb0d4e23bc431830315a21a344c18a251686083439f81730e6207dc19984ae8fff2aa420a8471094e129459b42c996d60b24564867f079a2efc18189e2895f119c3ff43a1874212b42578b3692272e8435c42c9882a1214269847883d7259c56788e11592010c56789bd13be)))) (q (q (ReplayFast.packedGroup 6 0x102a28ec9a512ba1472656cb23090228fa655c3c3147d24fe121893e8cab2b3419682510ca9219656a860910c924ce5668305047624ca47cc095062a19923afc55511f1193e00c801b003a193a321c6430ebe3c22654cb1b1845329e2ea8406994b134c027805505b22712651c4df05ad328629a8bc48c932b2c0c58648993f062c56545e395aa1a5435c82430bc5327622c869499370c546274c9387ee324a64cc4e90f013226269842b1911325e25f83b518b5215629a8994856f0fdc1fe82b6813b027442a4c958f920862436c05304190af6191886c856f0af415b4c9386da0fca648c6770e6d2ce62be8b3904212c1e56a883f160d0a962be815705490fb602783ec991f05440ab82109917030c13d4c8990ba12fc2594c8793761b7435042bd85820af410840bd95a6174c05e49fb93f63c0a642c24f0ea1320e585899c9903040c08f83ee9673023c59c4c4b9826312a63fcad30ba623c22e8c5d1064d31f633b80570e5931ee56585d503160a5a236c55508d931de4738312909b2b4c2e9884c98eb013c1fe8a829717134c25947078e0e2e2c3644b879afe0c92161c887170e0b0a625c0ed189531ce3a1811a897b1b0c25e4c71808612fc0894c6f9c961dfa636cb6b0b0517b62df85ed0d021d6a601cc03159131ae5648315146931a66138bb298cf22542468c0498cb239418c86c898c7010c0d787bc98c323943d288a098bf22445954c5d8cea2ad2187c6a7093d096612c830e914322ec450422d8bae0e1c2d941a1845a08420cfc19f0341316e0698ad88ffb23a43fe4c59925e38d212dc03d03e5029e12d80a6970702bc3204881902a22020d8cb83093d05b60d8816c97932f240f74b5d83622d7222ec5bd0832117222fc24908bd315e12e830905f531564f182108fb70e7c3ed468b959a20cc45d868a922f175c48b445f8832117a2d4cb650b51314e07289f104b931460de83428e931d240894c4b9c6a2bb67258b168b7710ac62543b9876a0ee2266c5bb099a2bb2627c043097e0442626c5bd012a0a02625c5d30b4d0ca60d383288ebf3b943af4c49902a2dba31ec797159d09e6564831504f228d231cce871d3508ce69282331a4d16fe6a586390eb616fc31e42b993761b744cc42b785720adc48d4c05980a34925f5caaf07c92fa67818a331e092d1654888c2967f27c41c0820c9033349440c8d268e5f2b3c263872e909b004c007884c85c71b7c12182e2953b2d1456749c98026005459f48f5832a066447a4863959a0924431434b8022003c54e42c985920d2a162c2c506950b9e16482e686770b14173425984b20cea3bfc9c90efd2f464e48e72962f272473840d581aa2c5a192cd9b06492aee6988aba8bc317845694ba393762e8a46ccb0b11b1172e18c85ca97272fac56646618cc22b32279c4f315a912f625e8acc96df2fa456642ab85562b4a5b0cbd115a911962328ad4958b18345b042f7937a0bda52bc9371589248624285df082a134c052837908f918b63168ace905308ec49044058ab61012067c829172500ce06780328b0b1614568435d86c20d724dacb6b16dd10be2178ad2824719dc19881230e61240652b875681cb06cc0724757920226d2257c757095d30ee3d28c3a988f02240534c2399463284611888494772b2c3588a3a988b0c641848706901b069c406463d8c7a12ba621c17703dd310604980ca987f239441388b0987b0a5c036829e98772394413851e8cfb35fc33e484182f209f20d0c1a11081286e4dd899886d30df4108836907e125064a6894114351426284863698732b3419682550ca91d5e2f685070ead1ff633787fc8a3b249c4dd851c986f26ec4638998986b1ab4235422384462aea619c0430bd2044c18486c897d71b0c5f44bc38c162faa517c6e3161526ae3d28bc291a328bc46889aa97f30df41ea48ad915a2fe2618c371042118561bc861488ab16c423d88dd09c21152617c66b0e6d30b627a84f7155e306a615c07d08e530a6057897a8e3f142438f8d26980f137c6034c27927224dc495490182f21ba2072c0e512013096169851e8e3f340438f8ac8984700143a44c2183f205e42c14c1f955e0bc2447c88f0d7930764988bb28cc3239c330434f869e3bea5f5c4d3072a2faa4d7cacd01a226ba3c4c7890a91306e56685af0815306644882fa847b135c11e430d95aa174c1864c17882a047423d4c15875623ea38fc509060e1c7c6924c139b320c92386cf03171e3c1225ec82711761c32202c5f1097a1012608c2950c26287a0f5c93113a607aa607c05f155530366978aba87b30f641e54bb394362ecc50b422f845e150a51ccb6b1472287a605c3f7139d3026448816c980f10c411e44f38b7a13ca602c4671a4d245e2188916965b391c5964c03808629ba1ecc3d907913006126824f04192ffe036807d14851a3e56680d1135d0e461fb8390847b02a42384185959608f40c2868e963f20fc558427f84fe2c7c14047598a12355234dc5090c8d18c61e1862688df18c434d846e8c8b19143ac4bfd9c3e38c25fdce4717f32cb47364bf795920c0c0d38ab297eb156c56f427596d2001413a4bf39a4a349c11b822710312fc6121824104922b2c5accacd11ca2d625f7c403116608325f6ce8109cd189e23d847706da189a17fcd9505fd271623d806f13892be649881ea8c2b) (q (ReplayFast.packedGroup 6 0x364e1bc8ad299e32b3c0488cf09b2308443e4803d14dd2f4e4938bd290db21b4377425384a62b4a6c7c3790de9362653f8ad084372b242aa821b03e5361e1b283d09a072b3412187a50e9900ee564803b1a661a4437744cb8996340a41ec8e51079348e6918ac89b0b06e41d188b29aff35445694d7d91222c8256cc383096e2b626bdc0db007206ea6bcc6b11376239c36e87328ba317fc2e8416982d605a434485d09abb274c6ae4d739592069c6014d7186e2120423a4d6f959206ac6354d6b8aaa0e5c47b4d67912234641064d65812a294a469c5d30832234a6b1c4190d29357653f8bb080a30ec40284c198606306231ac635089d356e2aa80430cfd354626f837916e9098e33782629a9f02bc358829a9223244410844e5926213926a6cacd155e102a56cc0e915b135265678415188d351e5668305112210226a2c41511990cce1988333173d350e04a827d05d216f435c4c41814a31026a0cacd12662cbc34745a995aa16a42d649b7860626da186cad509da181c1864d3f8672015c10c4b638336065c0bc8b6315a1019e03384109a7b104456a46978d2e1a8c3104d3b95a60de43ca48b9835622e216bc3a905ad34e611d830512190c1e1838ac89a6f0de4694417d803e0064591817d148534d641f89aa9a672b2401d89e2912b141c44a8aca9a631b144dd846a909f083c337884e99e7135c5cc46d996f21b62664c0d5056a34022c1c4410b05027600a809c9977239c65d4c97872a325a644c395191131966328acc837700440dd4b4592ba2d12630c833037d311e6798ace88db0e5c23644cd8636133222fc45f15a916ee2dd8ad49877209c6304a3998762b322d3c5551471133e56a84cf0b4d2ec656a86cf17621a525cfcb9f159929ce5398ad4814f109c0534083819a020a508c09119912226218825f01ae1d1a438c969142106c656581b10e350eae1d588708587222416147078e0e2b3253ec23f188d014e1d6805291a329f446848f592ce23d2697c093089934b600e8019046d34ae011801f046d34a62ef84729a47010c3de42978662239c14b4d21959e0d942408b189a3f02bc4d44d1d808a044268cc62314fe2f8450e4d17959e120458c810308f134561e1895481ff274c5ab40b381fe00a4059403187e600c41f44d1193a62c023e5c7cb1591343e1b18ace9a1b188c2254bbb97762b3a65bccb715a9185630a837907e532762bc8a1e97032e045644afd993a2b52420c3f115fa0fca2c1c367087e21042c14d0b9592155402184c70b260e5c4f18a0f06c6204a684c05903f1341e56688e908b22d6a682c9d315a1123e7838f3d091d2c9e56986f3164e145a681c553162933fe56889d316f533f6567809516aa112c1b387fe99f71cf439a46d986062e8459d461d8cde1b6430e4cf98882046a5ddc36308952c7e41f8acd0c1a06d45dd45f5963e2b320eec1df03ba0442130c5f504c11d860a1876099ef04cc083851693e705dc13d4497959e170424b89f299eb15541e744bd897a2b321fac3f515a52e7e2928b9f0a3d33ce0498cf1890a113a4a8c95115a933be121883f106617345654ced80862b22675c6e10da2242a674c57700ae334c5ba414b8e5a052c39c4ce7959215546014ce589c2134c3504ce395aa25744a8cb07176a2542053c08b014d0b5e26982d699c32b4c3e683f586de0fd266fc09304fd332e567841706c611425bdc6230b7a1b3a5bcc23b0606179a4a4c33106660ce4566894915612d5e51586248f4f06d43d38acc96a72de42884b25860a16f41248b2494a709242de89d094932b4c2ea8a529423211447e4235846a2b221aec35d0419273e569837916f5272601f814502251ece1b283d48c6b22941e14235846a15a4569459d8126332c13f42358c122b3430386dd046a15542c48b670b3a18242608acd1092211c585459d898229a441f82f5159613241cb859d0b3e15f465a8635017a08422cfc5550032006c5ab459d87ee0db42ce89bd0b2d16764cb8acf0992273a260cacd0f4a1d3211ac927159e182456686dd0b3e16244e486070c122b3466f8a11062a02544e88c4d0b3a1a844ca84c109c21ecc524807d042208d401e8755021e00b45a9837915a5337e304896712d229a466b425b84b6084266ec3151649336e4f183890f2d01d603a8cca822b086c3e48389012204524e4c609159a20cc3d2874c90db1f44397409b8d4a21b2041c09b0105220605489c88ecf20cc10787b10ece220266cc02d021d2dce26f8b7299af2b3440a874c99ab0c542be8b3902ee1582653cca715a927a62eb89e899a72d341f5415b82b6272c4ee4cd195aa174c3e685aa95df02442618151021d296626389ee837706ec577444d959e29642264ccb959e01f452c8cca999f354c1258d6f112d276649389d897d72b341848bea90af0c2442b4ccd803e006405183c308ed332e03e80750899286e3628a1a9993121405181430195331e2ef847c998b134c1bc806e998713c4277885c85572b4c1bb84ef055533062ef87c316ba26a23b9c3770ee532fe05780ad0c3d042e564821f007a308204ecacb0bde15f404e41098212042c0f84b5387d62d4c1f84cbd95aa104434a4cbb904e1f3c5644cb9811a1c0211bc237159132de41f86cc996b090c419827e9967107420a82f4975b278c5d64cb1805e2a0a657c2431066) (ReplayFast.packedGroup 6 0x364c3268c0d15f612042d8423d8672088c3848acb10e21c3c23c82a31592028c25684a9037a32343788713056a127c25284ad09522b2c4988a570ee2182c3668a81182a10745488ad31a2633141bc864f1a360e8411e8c0d026a34ac1b4449f933a18944de8201093e1c4c378899d137626cc4df81bd191a349469381db1042111c57086bd159e163c5a346bd96862b4224fcc0d1a36344c6a88ad2890334946958c0e88f31ea449c88d4883b24c46a88ad2870b25744b388d913c22be46bf433984462b2c0de8c8d0146034c5648b1f06720ea426d8acf082a233219cc60d16b107fe0218555097e0e7c33f40a3870a088c0de8c8d1b72137c3c48ad50e1e1bc43898709056a0c64051836d03fe0e140518223037a323426f80ad067234dc56941ff95961f5c43888ef1a26346c6068d251a4e20840ed81ff083a259c56788d90902210c3bc85b083ff1af40ff849e8673120456740a39b721e2456a838504461c3c37887130e1206f464682b506320ce40de8c8d09be2b5437887130e12349469382371042076c0518df7159621c441181ff08f21af2411cad510e211e424f4339981a346c68987d7067202b4411877b15a5208e0de8c8d00ae137c4ca89371272341c068814117ee0e223ebcacb10e21bb44ca8dc915a51bb656588ef1592137c20e8967159e23640d188430ef227843e78d930dda16c40bc87d103ee37c44da8b728d7b2b544ca8b09124911e623c837915a5127e56a8999132a26cc3b8844715d111e620e8479090a2b3a0f4cacb0d4e23bc416886f0e321af424f84470fae07a44114df9852203841064df79a5a08dc2be8a11159d37d6566845919ad36e63898931086d35ae536811a89ff06d427f4ccd9026348a411c8ef104516c623c85b1015e178433947898f122b3a4b0c26b15991e261c28223037a323415a896111762b243c48d131a36303420c8b470ba62b4a5a3cd2b1a5a0f0c2d88b4706da333411b49618b7a088c04a84190632131c6788d210a922b345f88ac9143a37ca2a4c4c7012a06f464680d11aca17221c2c2230e26286c4ad8961159e35ac56a82b50de236e44dd870f037a323418c8ac911b2064c1128df5132e276449d8043098e2b446f98acd0a92034459e85f30bfe344c68d8c0d1a4a37dc4958acb065a029c1f28beb03a60e126fbc4c700862c9462682b703c20f326fac713143625845678d6b15aa2fc42de85a915a537ce56784c7037a323418c88bb17e2313404a85bd1b4a01d44e8844b14da0d942e44db992be06640cb831d18f21c4c61b4c1f999e304a540c5e10b1e1b324e5cacf012a2b941c489cb092a2a0241dc303183d159e2d68b67080d157e2af856715bd1a5e4b48696900f20ec4034d2f8032008459d402f805600bc3774b81878634bc10846479702191a03ecacb014a01f414e4a73820608422c8c4f90bc2164453948c59b722b2245bc8b7118a2b826f8c93b16d614e43124bdd806208425d3c9c50de52bfe5ee8ad08ef72574591868c86170c2c2f9855b174d1dde3bb877b0eba38d2287c9a50da214c42878afe9a7f0c741a145fd9a2637ba2f8c5f10bfa2b7a3a6c579021a1f2469f426b8f4a1d32133c1390c8107c6133826b03e1040e081812b08f537be68d8c0c9bdb2b3c08e8a3e9bd70c743628c789bd3010c2638a590d212ef604a8281189a2ef26f3c395101d2a6e1d18a9a8e03022c3804de58bbe2b4a1c8c023003a0e4222ac47b08ea115427088111595378e190832f15bd378626382ce9bbf183428f423984722b22137c37704dd37765ae820c909b2b4c2bb884c922b2c2c11289f10419241e48a89070e2930765238c1c9bb735b46c14dd9806227122d5cad50ba610642d546fd8dfa1ce26ebcbaf1332257c5854dd5924e2d5a6e9cad50b7a2b3456980db01ae334656a841919a12f665158bd8862723bc189407d80da01f423b4dd187e20fac2bc87e28d771aec5684af1948e2bc20d0c481141a06826e7c4d108fe25525b0cb2308322d8222ec4fb08b9345620a8d149b9b2b3c20c85bd0899372e2698c9290b3035c2d7838f06c621625dbcacf07862edc5e34dc9927624c46a84dc78d3221c26e2c847109d370e2638ace9b8320fc3674dbf8c462f84225417d814a05f258ac4c5162936f65d0863087230f0c1b2839097cb137456f473594562f9214bc7310e6a02bc14b4aa5934226623f1c93b072e2eca375c5d315491aee0bc86bb176a1baa1b9c3730fc52f666768b6b17b136ee027821f043136e6020821f0ddd36de06080c503ed1b9e2c286e716d61f2a6dac5e70aaa167c605821096eb0dd45ba4db395a601a26d8cb0b132536be6268ace9b4f05640874bd997b2369a1dcc3b915a936b61be857707da24421f7c37d06de0fba5fbc023003e2b240bb87c917ed36ae5678abf012601d40654da996d61f9a6c3c3f71b0d369e5b58ced0795369656780950b7a2eea6d1ca41144a287a6d0ce2901e61df25d7c997175e2652587c37d1b3d0da64988b0b06d22c3a6cfc36507a535766ae8ad49b3b2b3c1e1844c9b3726cc4cb496580fa1122430c96510c136660a98091021d35ae4ae8a1a9a13265c4cc8969161528ee565883f14752d3e5a7840f00be3422392c33106561c9254bc4ed1ad5149e54b85210a4e272a62ec8e90dba31726cbc3ad11ed36562aa83971741))) (q (q (ReplayFast.packedGroup 6 0xc1411d80d10e2e24cc3288ac903a606bc0c28d131a3630346928d271a5a34ac11c8deb0f120e1c021830501a22b3c26381fd14fa2abc1b18a79181e2c623c4c04301a20c1456a878900860c1425f85f90c0a12a44e54789959e131c04a81fd0d22046c1088a9309be04846fc4651837a323418e8c7912760e541c98deb1592034411d830503a62abc6898a7d1a362c8c55b8c0d1326265456a8d251a4e26fc4d989a7105a207441086508edf3584565800b0a0e1dba3bdc0af0e8634c239cc00b1ab21daa395cd591ada225a38fc41706e51c6e1c4811a8e2f363419d80d10e120cb439043438e2e1c6c38b827101aa002c1cc8ac9001a36346c58d7b01ca344c64682231ab21dac1738ccf0cf2092c6a58d551a020d0c38f8c3b18f11c6e19d827101aa002c3b58d5904451c5e1cc8ac9063a31e40de8c8d11f62b346c5833b0f4a2e4c6648d4b0016355c3b547099abe2b2c005876f0ed61a046a58d568e0f2c2c51146f180061c32376c5df15a50c6618c83090e0d1bae3cf86628d7b26943688bae8beb23942fa46b5812a16f4351c24d143919fe66e831504d705dc108838904d519ce5688a2b153d195604a8a1c857f09ec15f871a8c9f12ec6f3464d8086370c0884619959e105469045fd959e106465545c795920d942aa8c548b6f174c30c45b39146299a2d8c66f11d221a2176cd251a4e34b440f82ec8b1f0aa42428c4085572b4c1558ddc8acf16f42b3823509da16ca25cc4b904822b2a25cc249033212e211ec23d159d160638e810e89b72b3c11e8c008973090c1248acd1572198225acba91775127e3cf8b9488032b2c4778779080106660cc8191032e2b343d28a4b10790c4e4dd83128903242c567447593622a9218bc423159d027e04f847484c3170c18b84b904c10e7e1cf86070a9510ee04a84c7060a258a203c4ed0c12101a20fc3150b99107657a8c7e880f09240f743a18c1a2c821c2cad3160623c21b4c0950b8d0ce630689ec86532b343d088470cc503a626d80e9084212ca17cc5790cee254c05142d58dbe36cc28f42ad910e0ab456541ef88321baa0a0ce290d0e1df203ec0d115960cb412a89e9015a175c26f836d16fa01f40a0821083a307440f7423d898e36920a0c145009a0502029c0531a0106ee2d7820d0d4a00dc0dd40a389a60b52029c0a300a62b5421580a3044606f4646805315aa2b2411e832901a63214044812105f10ca6194800f1be50ca60298ad5065216f456743298446028c0298ad515921bc411e8bf104a21e943318ad30f9a2efc20342f9897e172a16cc14504d700f408d4251856a088c051805315aa2b240de8c8d0652344c68d8c0d1a4a349c11982390856305426d8ad50492182c069831904a216dc64b81af0ca60cdc1ca84b484a316a4569423d95aa06f46468acd10c6182c0d781b3192d0806448875083b7274c56841d3834e0be20c2c1a703a6344c6928dee80a7014c4e98ad080a7076c05182230e1e1bc438481bd191a0804128826b159208f419c8053030a2b344948df508b2200c16c80af0fe226420c2cd0f0fb5014e11187090146076c10081bd191a1bc4387825104d61a2c11e833915922b3415a8369125237d422c8053042e21c416c85ef041a1a8c0b987f1119e061460285fc86d32b2406981ff1a0612fc48783190b9617341c44339837a3234000833914fa108c5674339959215540de8c8d199a026a11ecac9159a1bc438782510e261c2418c899d0e4e1f0c16c823d0002026c409817314690b6642487b684d7088c0de8c8d158a2b22128cb2312d2259c4c68acf0976379c306823d959a371466b420183b6088c0de8c8d04021dec569420183b6028c11181bd191a0804270898913760e5411e8ac904a212a43468ad284a3305405680d3063224cc35a87c3113206bc56987f1135108f64dd80ad137a1384566826b0f4a090c41f8ad3142e0de4694857906a22bec018813d0b010806111870f08f2076c0de8c8d0146034c3788713056a0c644ce893b126224dc4938d07097e2b2460a8043040206f46468319095218142fc823d0c1612a40de8c8d159230540698319034e09440de8c8d09b62dd4569425184a20be457e8a7d1ace2b4211ecd131a3630346928d271a5608e45648043097e272a100cc5b047a22ec1008654847b08ec49986b5101a06bc6898c971a362bf460686231a4a34b46958b3903a619fa100c41f159d07f60a18b7e83b71c3c3848acb10e2076c15189390d81076e11e833904461c24565887101461c3c3788713037a323415a831906d20e1468d8c0d1a4a349c0ed81fd044606f464680a3047a1bc43848acb10e2034c49d8b0b09b612fc25982251596295c5648c1505b107f64ce89bf0e4e26cc39588210c4a08042238ae103fa1f643ea8a1683fb2b2c33987170876090c0fe888b0d723134567438595961bc438187131a2623bc1d089bb0d62267439c877107090e864778d1315922be406986f1111a0eac41f87a516b61f3c56989491aa20e9460c43858fe610021b4c31912ba2c8c4b38acf09ae0da46968d2b07862b2c477847911b22d1c21e877915a62d2c2d84369981a346c6898af90dd908f619c82230e122b2c43880a30e1e06f464682b5095212b425288ef08f20a8c11e841112ba26341c287a110861de457c8acf1a26285c5698d1b0af2) (ReplayFast.packedGroup 6 0xc7468043e786f2177c26f83e68f2b0aa466f450f9a26143a281caed0a061d74718478b88061f3469d477f8dba2c723bbc18f04191dbe0da830305f51da6055841b19711d2e36289a5132d1ce62a08b2a8e570fe426883f28e4f324c10847218b4e0f3a38bc4bb0ae11c26121833118490c7618e8c0d15762ccc69f46eb959a1e945b746df8266041c37a46d58786113a369c50906d60bfc35fc5070bd11a66606890303791a5e1ca8dca8d1b131c587437589de0dd4476468b99ce02fc51a46538476340a328c5d306f2301a327c5d312f118f63d187fc8c6f10642e98c010acd185e56a85d309e518461bc84df0d4a184410645f58baa09042b345e99abe1a6a2dbcd69170d15263d2851e837b06f46068abb16663142287c2e71a362aec6808c50878f0d4c68041278ed2049a094c3c709021dac12581288a07393458b44ff9c9a2f42271ce4d0efd132e4978776898b24bc71b40ed81da1dda192cd8106490bfe6c082fe897b33246ab449f99923562005ccc90015035606a8d56890303546ac43c781aa002a183c3070c6d0d4e1838d54863b0c741a941bd837a0d4a107c907041d0ef65c08ace8743069c6c841a1905e127a074c60b01d105ae41d8acc82d305ac0d0416582ca05a21c8c19316c50dce36a884e813b006404e436d8dd62b321a1c7a50be90ce62db8ad286170ea419c42fd87422b32168c01f1a5d0a6636b869682fb25740be4279950a1b4a13bc31b0995063e1cc8d7a82ff05fc0c7817b02d60a62138cd1115a9088e2818ad4827b19dc198813d0e6104e619880af02721cda0f8c4c5061507a61b6839083a71d0c5724143923a2462051c39501450496092814304460c743458c788287340415a80d5024a362c39c82c51826050c0e98acd0dbe28e20e9cac90d16242c56741259592074c5658125191a06f413880d50e12357c111872b0592304c6c68db318c212020e9c07d1c2a074c1688ac90612010c56784c704ee06d42aa861713c607a45648555036a010c6d9823b012a09e43de8c1b082e12d20f4c1e9195e23a43d281f085a33754568427780fa38540e9834303a601f470a8b2f05a2259c4b482fd044a064c0928acf05a225a44b38b230a82151c0e98c8d037a09c406a83730b5e09dc6c682230e720b14609814312562b4217ec8d9129a251c564830905f90d0e6ea8ad085a301f470a86090c1a249c0e982f5129611e41a1807d1c2a249c30682f5128a150429d800111ea0dec16887950b5d0b46092860903a632340de82771b1a0b443a5869486872ddc3a58694824f1dac09342fd946a05e454f42d184e20354416876f058a304c111814284ef1824597883311d20b445648ce7146a2b3c02180bf098e07c43d1879f0822362434a41f1872e2b242aa8b95186627bc02d85c717f107a6564830909fd074e4e98ad08253304c1624127983e0b12092c07d1c2a04941a181270686088c18e8c79024a01f470a8deb02520d2449389e113be0ef2094cac9025206d44d741299baa2b42093cad103e2049c3d58bd2824f088c5658129019e29fc18e8c79069220b409382491979049e564830904462b2c09480cf145629fc18e8c7911a20d2468082b5008603440e984091a26049c68d8c0d1a4a349c41081e905fa0f1c532811a83d33494693881d10f6226c46581e50d7e1a6440c85fb03d107c65648309008603440da8555146a07c413b892d024e2e2408d43bd854610445bb86990c421c9c5e24343824a363468082b501aa034403e8e150e7235641628c130d020cb43908d410f562f4c568412993a62b42092c1250251050e6ac824a82532b24184804301a20d0c094814318c218f2094cacb00fa04a470a434380fa38541a18ad082532b241848555008606d44f1837d072e239441980d1097a04a456784c7077912f64728acf1592155402189e306fa0e5c41984c719e60ef61ea85c7124e05144e485e90a1d049603e81251c290d0e3d28bd2825318343d28bd315a104964198c6106862b3c564830901a231c40928129189e026425f84e300862b4c1de867515920c2402184150c9e0bac3068a470f4a247c2d3869d1282278c3c5884b15a621842ef8452877b30541ca840f077a0fdc66d82eb035e2b621a1cac918c20c2402180d1068613240888095159d0d0e54a8acf124e32cc3468ad286771e9460e42e7837a09c2128cacf098e0d943c3407d80fa362c19d825100161ce43b7876b1aae352c56688e7097a31e418e822284a3035415a8d00830b2b2c6b085071bb501f60c28d01056a03543ea81851a020ad406a8343060a01f40c28d01056a035400582510ca22b22128cd4b1aae1dac1738ccf04460c746f58c7904a2194c06a8d4b1aae15246b687171abd15266c1848d0a91194e56a883f12e101f65658d610ede0cb411d850705ce360c6b68d571ab2352c111831d1bd631e43eb865300f91f5e18e8c7915aa20cc0df47d5991a06f411187391ab20b9c667824b1a9636cc61d8ac912162b3a340cacb1abe1a046ed47b78286024408d407d837e20c44178b0b156e01f44dd8baf10561e2638884788e2f09241828549055236ba329c60b0ca6325c0d78ac88a930c1455b8acf098e02542a485bd06ca112a328c1851b6630ec4858ace830b340415a80d500160d0c6c6833b0e721c243b7876b0446355c0de8d4b191a)) (q (ReplayFast.packedGroup 6 0x2b2214fcac100e236aa14cc9bd06a109e6416888a83430c3c565417b8eca2b3a0b4c8e90341059e0bd816882cb059c0b2409d801a0272130c7c5159908fe2328ad484430dd45694219847e1da20d8c3431599045608a8306835b154c130418f90720a620a5c3930e3d0526006818e822b0c741a940e98e8e083202ac4e90f0500ce02a84db159200cc0748c3b159620043e240e9959200cc02a84db01d2209c56588010f8903a6564803300aa136c08a86dd00aa26ec0198acf0976136c47386b10f4a0e544b0890901d21c2430f4115959620043e2403380aa00cc13c8ac9022a3754515892709b61af43d284f913aa275c5698bb3149615ec3fc87f5148229145d781ad173e267c26483091b662b3c0a5865b07ea062c2ea832b04aa36ec0a487610e99052e565882703610456564803300aa052c36e8a95190e2b544ad895f022a31220a5cac9006601545658ce3104e23944dd86dd0d620c7c643895b12be2b3c3d184cf117618246d9841d02961e5c067804511b105264dd87fb0fe630f45e6829e828f0fdc3d94133811604ca08ac609113100ce36e8033159e2b243d2805509b626ec3e288e91596095419581a715a6062c2ea857718f60e3461e80af0c3e31f43fd856d0fc6015e011868c806701544138ac9008623943d280cf18760b540198c27145e1abc622838a806711b43d2805517661fec02b846d15a62b240198ace80af26ec3f940338f4a15dc41388e505aa30ec067804300aa136c2638c3300661b943718ad70c262dac5ec836706ca1c541c4811506f606046b987d918ca030c3e54033828e05244f8803300ae15dc0218a39188a06b419981f118ae0e0459f85ff0f9a061c293889f043208842e2446d80aa136c5698055159211b43d686091019107620e847a8f5b1b744dd87ad142a1ebc55089928fe71b7463b438d95960954569818b065615dc0d3805701ca0e34670856c896f12dc6cf47ed898e2f1a3e7c03717811e8e40a8c3e899f205433142cd93f61e8c16684ce8f9308441b88ba681473c0c78288a70a5a308a02ac0a315aa015456787c515a609b442684f510f51f163d2880c8acb27542b2472f95a60604392cbc10fb101565648acb159e1c946d98c3b00a91c96565882712c101560518ad51596239c41386dd0f9e0c7c021872f00aa0e6445946eb89a60e545cc416f89ee05ba18cc7a5148e2eca051c0a3159109c605284851485028e56786eb15a62b442ef87a5014620cc36e872504e22b4c42689f110f62582138c27102fa0c640d38960863320cc13684f915a229fc1d98ad3031615dc2ef83790dea0c642bb818b1b76010c2ef8bc111d218c410884e1102235c23b3c37d043e0842375c6eb18762b2a375cac90dd62b3c6d9890a8e5f2b4c4268b3e8dd720cc4b043b39646358a1afc35f1841028e63080a2817b2b3c564804310d9028e56980bd0cee19d42bb80a2817b02f44b389690dd62b4205ecad315921b7433b88330e5e15dc3b38acb11ce1e9418f8ad113a62c042cd8339017a063457183b28ecf09b42cd886e87672b4c4e183790aee2b2436e804306a20ecc4c9821716150ab66bb82ad1ae91d1600c801b01e51cbe568870988f62b54138896712d21bae3f9866f0ecd136e56a88331ab90936567824d06fe136a1aacacf1cca121c1aa447b88f62b2213cc9a304f1133e7818f0513f624d44ff874488f7133c23d8241159516d620c83c314850c3e43f830e88f7133c36e8cbb11ce090c3f686610e120b544db43b395a615dc56784c70ba61064426837908062a0c1fb837d08f60ecc54e4033835200ca1a8c4e119a60d42236c4ed08d90e7e2b584ed073d133e5698acf098e27c42da8acf098e1b742678b6b17b233b456483650f922b2c3e286ea899f2b3c569882f0ba6133c43b45b58ba60de442686dd0b6a2dac5ec8ced06ca11ec565887b0dd516d65678ad3105e174c267887688f72b245678419104e239c65d831f13c6231437783c3042211ec3978aef09ba16d23e4cac90dba131c41388e719760c7c37787c90122199408781531af121de3f687fb143d20be276846d15911f166d987c48edb23ac3b644cf89f2274c267439f83560e7a3fbc7450e6515b661e8c94883b30ec3fb8acb15a6062c417826d083a21dc4188b0b0fda1fec2b648778fee1fb445046999a361a620d8c877036106b60d381ad173d226612a8db30f89225e4198ad4904735844118aca911b36cc17d482f905e1eb445043b995aa13b430383b889ff2cb427f41438da2050a35ec9270d79222e53f8b44910f316441d45039c3a140a411c759104514263ac85088b6f354c2db4503898a140a43dc0810eed21be1388ad090c70de426f8ce888cb0904232484f9b1a36cc6c5484b95a6174c3e686f2907b132425d899a828725740a147fd8af215a43fe483b8d0e2bb2411cd69103f141c1b545c58b9e171456f481983722b22406cacd0dba2dba3b2c0950ec90a7619888e5053911f61e1841508f918462b48610894724ec27084a313251ff63d28a16843f087c02780728fe32abc4b047eb8d02352c66747e78d8a2a4a0a1c9a502851f6656986f516ca145a37bc41b0ded1f5e0648c8a8fab1fac56a4693959a102459786928f4f1e9c56447bd959206ac2aa87e68f473c0c4ff8f04873f15541cf46c38d8623a44128ac88f3f) (ReplayFast.packedGroup 6 0x132118c6090e0d06260c48ad282cf190c56641658b5a2b52004c9c7001105362428166813b008404e40738f3e0f1a026c33702c9010607289f111a6194451b84df06f22abc106848508fe120c0b7837d042208c4026804100e60fac0a6868882d716f40b584270b511d36418882a8d97033c3658c270d611bf60c585771b751b061e48df107a51ac64dd88ef0d8a1ac45d7882b0cde1bf4360447d986211f2397c9d70ef2201a38fcad306f2137c2bc851b0e122d4c5a689c5009a3742384cad316a61852383c4ed0dc50ac66928d2704660ac235ccad514ee2a1c35c46e9944a1ba2224c49108911ba652087068dcf0edc4d0899c8dcb2b54548882d0d191b8e1cb875e83772b2407083030375086644382190a05061e3de821082db13c40c3824502d9086610c8e288db32b3c20a8d9c8da739e424388748d7f178434646bd93a637521aace7906a91a3656a868d0d991abe56a89d30d9919163868687091a1912136c5df0ad20de40188630833b2fa40ce826c8d4b289c23e468d976a1ada1d6c379006106262ef83ad0d4a06241c2468595aa20b453f80cf19790efe56a83bf07661d02296cad306f215dc37a45019e063c14280852d1389199e33d8dd50cce2d9c30b8ad28cf713e44e9861715a518e624386388cdb26ec4334667846a249c07f43ef87de0842200c4011595196e3b88ae88c871e9420945c5907e19822c3c4190779159e5668a0b12c114fe605823b0db112b60388210891f1aa4235440190861002194c95d137625841948849190512063fe8030864b2e1c35f832488bf249456542579dd6095a21bc425084e26021d2cf0b091d0c1e40d868484af3bd43c88ef91e1a095c12c8643067d09b66a582ed126a1a6c44a875a8433126c70a41bb8f760832075c1c7130203ac10c41158b8a159a05ec0bd1a020452085cef50f2102f640f8d5f1ad22b2c1b58c670da5015e05e8ad515a2274c0198acd02160cac02b81bb15a5089e0218ac28377029456a85df0b0e05f43ea4133893e092a02bc033159a042c567808115922b4c136818b0bbe015c110813280af00cc5668ac9034e042c569818b065615dc6dd8ad10bbe0de437a8b8f159e02f456a89d314fe0c2402b8ad1017a2b544e9892716ad015e02184c70dce0d9c5ec86e902f22f043e582111be2015a085cad30aee02f456a8acb105a00cc5668ac906122b3c1bc810b044e02442428ad114fe274c6ae87d5173a0ecc51b871d013e237446b80430292131c47f8ccb17aa215c1068367044a061c3738cbd0dea23ac3338cfa826713c40dd410b95a60de421b8e291cca2b3c77a80bd15aa2b2c4168033159a2b2418481a71b1a2b447728a7f13a635745ce865b01e60e94751810b017a2b5456889d3159620b40198acd15922b4c5678d5d14fe2e741d98379095a0c1c6b8813309de150427881bb0b5e01943a94133959e2b4c2bb8033159a14fc288812d030e0e9c0dd84c702650c1e2568033159a2b4c56880bd15aa274c565882d0faa29fc5ce865b124e28ac4b3896906f2084400188ef0346288c3fa8307034214cc18f853e82173854085812510c60e5c6d08c8d1e2613a41738d01037a12043408c13127a2bb422f870d1be22312256cad1017a2b544e98dd4874b00cc5668ac915a202f456a89d3159620b46ae8a7f173a0de42bb81a701be0eac26988c9078600c425683a5166d196e05e8ad5159620b456889d314fe2b4c5ce83790aee2b24021867a886f2b3c56980bd15aa2b2c4168ac900662b344988ad114fe274c13c87d5173a2c8c4b383790cb610dc05e8ad515962b444e9882d0faa259c4b4893114562eaa21bc4c7021602442428cc50e3a027c51b8ccb10ae1ddc21b82250e0a19b2085c4c71592010c6c380bd15aa2b444e98a7f15a615dc0198acd0612069c33d837d04220f3c1e8855d06ce042a33dcad300662b345648309034e060437a8bc08cdb26f465e88c70cf5196e05e8ad515962b4413c89d3072e2be2247c41d091d117e73c848708bd19265678091090a11422c3c243105a1922232c46515a913ce6f883c880132a34004446592ba088a22fc78108c90d7e19f825886030d9c1af40bd959e00cc5668ac90612069c56980bd1276249c4988043098e05244f8884d0aee0de43978d87041a31d44448210817b00cc5648acd08be069c1848ad309e613dc27a85af0602161c2f985ff159e106405e8559023a025422644f380662b3422f8609159e10645648309034e2b44279858913a602f45b5862489e700cc566845f167a2b4c2e984f3159d117e5698033159a2b240d3845f0cb6168c27b84f51835196e5698acf03de00cc1248acc88bf00cc5668acf15a6174c22f45b9937a1b1433645ad8be616e42d6463f959e047447184508c6b1a9c3fb461f86ce0f52309cf130c7d15ee36289d88adb0d8410845278db61e72267c8c70d411256772889c8923124424a8ade806700cc568446586b6119223dc039023511b61a9825888cb21d423243f59dd20fd2232c78d06ae0e3458682591e1618fc19f441d94d61e3a1faca6b1df90e8674287848017002c3b5438d9e7a1e4a12bcf3d04ad0cfe79e833e87173cfc3c943759e7e095a1a9cf3f067d079e4c981e713290d4604c862086871f2456943338c6a2b3a18fc76d15a10c760078c08861f133c56643078742))))) (q (q (q (ReplayFast.packedGroup 6 0xf845948b3102250196565882d0d0a23bc5ce83b3042a1ea449c866f0db6045c0ac8a2b06920764032810082b30e5c0218d95141e171a08bc091090a1c740ac8116850f187c339425f997a1e845ef424b959e00ec4ae84c715a235744e986e5048620dc41c8acb16162b241258043061200ec56889d312ba0e5c2aa81b512862dc44dd82f502ca2cc4383811c849718945b58bd906ca0d8c021830912ba2dc44dd8b1d16622aa447f838114b22abc5d68c02837f2bb41c54169812e21820acc6c511de2b1c22a4139827219020a2c3a3098e1edc1c7808b0236051437b8bc6823b2b24184828680772b24021830904962b4c08e87a50dba2b3c2638ad500d22b4419d89f106f2097c0408aaf02b226ec149803b0af204ec1478d8702d2044a0accad5159e2b4c08e824b15a20cec4f88ac904be0204557837900d2174c20c8043061223a436e84c707ce09c40df857902760a3c1be8597058e32fc39885b51486056401a811b088633420dfc11d04962b3c5698ad1159201a43d28bb3037e242a0b4c16908da1e246eb4113822629641be8211005a2a0a01dc7a517661f8c49c893708da244c04b8a59100624dc49c8927122a30445b5803a851f060c392428793c637a4537425f959e04745698acb159201a461d890a84972b4c56a8231159104ee1cc878a8253095461c825e823b2b2408e8acb15aa2b4c2ea8057159e374c77a8ad10276095426384371b1a3a8c68983090086029c64689bb05ce143c2d6824b0252304c1478c1d1c52050434389f10526385449e8ee502d60f941988d0118a20b34362841d0c1e399449a84471156208c6928d2b180a024408d85bd05521d0c035828710d20acc14d81e100fe19bc201820a859b2b3c6e9890a82d727c40218309098e06bc0d98aaf02d62cfa149c9270aca37544eb8401118e257c5d7894b11b10a3e08e8ad5159e2b2c5698dd3014e04ec3d487a102ca242a053c32d014e27c45f5425f80860c242638d4d02d60d4a105c09113760c241f28de902361b140b2874300d6089409e82b314e905ae04582b30ef6046a0b2caa113761b1450d882b0e0a30d209dcac91b1a047402b8d13159e2b4c56583e7191a16b4287824b18260b9c0948ad508321cf415d89f10bae09c43438ee51ba63bd421b825502ca02042438e7917d607a419883210a26340462888230276099c485413b9c52399416641238cee048c09c897a823b2b4429586cb023a374c567411d886e14ac12f8ad5159e1b144778ac900860c2456884c715a627c41bc811d0f5606cc557825d042e022c159811b015e1d0c23587370cee0a642bc8c68823b2b4c1bc8ad50ba62b3c20c8ac903e20c241f2816b0bfe082c39e8293051e0c841e08a43023a1a242ac87d90276300a105c057086e2b442958ad5159e2b240b588ef04be099c2ff8b3d1a263234287849f0b5a363475186811826082c3338e1482d72b3c569816b1591099e3628bcf0e0a2f6a12fcac9159e2b54068825f09be2b4c2e989f106f2099c5f5425f84be2202295cacf1ba62b244858ace8a47278c601805b14c50d4e184804307023532105ce651c522b54569868703e2010c1848d8d058a050449e8aed0da60d5c1058f031e0a148c2958905098e02542de8dcd0b0e046c0aa811c859b3a8c3be8887074221d41a941cb926a1a9c0e58737137e0b321a9c35b06a51c661c78690886f2b545678ad31ba613b421b44cf8dc22a4a1c5c33717f618e41c544019376133a0b5cad504921004212816a886f2b54304830510ca092421b46ef937a104459887550815124e3508ce50b2e0c7e0988bdc80cb2b240da83090a8214cc27784f1160625d437785af1836022c0ee8065099225ec22b41018cbe0c7c0d081010e31032e048849301951cf61bc8dce88032b542de82490b510c4e56583130802231a32fcad30ad2197a065c15101951cee73c848717d910de21b82f08c7f02546f685c10c7d04062f081008e0f2b4453f87c710e51b9e0b98b048d33029469b467995aa2ddc65e46519dca2272321c579150518ee2708b82801712f4005449f893e002a2d6c5ad093d17a6049859d177630021bac4871cf222ac443837485ff142440f85e905fd06fe49c8937122606fa026c875071501062e981f10832314c026804086eb1b4c5fd837489cf1b14477860f185217421a9c78d06ae0d4a1c5c35b06ae0d7a1a9cb0d0716138c1a9825886eb0d5c740835909ce0dd220ec73b091d0d7e586841d071a138c1af45d18e7a30ba27fc89d09d10aee2ba84fe83d308cc11b82bb03d113fe19785d0892b158c1fd83f288db26ec36281bf02d21d32223c4ff17f6125431c846c866f121c19b426391de1b146e380cf184e098c4c9404f8aee013a003c9d30c4a289451485790d122ecc00387a9088e280a131c99712ce10440d182628c270a645544495890e0152105cef5090e0f1c7728359041511b61ad835704150dd61a78791071609641a9849509d101ce6a580731591013e027829884172c3420e837509c611b2102c20504161b9a2e2c5c515990c7600b81af063916b628782e70d3113a6786861286eb3c2c1ba44e39e16184a262ce1f098911be789846e87173c4c1c5438d9e260e32213cf130c750e8627483a0878f31bc3c1433789c61e0a05ec7590cf101ce03980bc86530ca4566404d8bfe) (q (ReplayFast.packedGroup 6 0x20b453f809680af029c03280070082182c56a8ad113a60e5430680df00ae1b143128b6b00ed029e5678ac9000e01043058ad515a235744168acb0486136c184808b0f56260c19683311072068c00087a9000e01043058ad515a2357441c883713a60e5430680df00ae18941078b6b042601dc362866c8117001c020860b15922b3c5688ad51aba20b453f80970116029c1b1866b000e01043058ad515a2274c1ca80090086183406f89bb12ba015c6d186b90c4a2dac51483cf00ee1cfc1ff86c5133a0814388830712f9029e00384bf0082182c3068ad515a2274c5ec80570c49025e5658ad5159e2b444e98395008612fc569892100c1022e5648acf000e01043058ad515a2357441c883713a60e5400484bf0c1a037c4dd895d08ca015c6d186b90c4a2dac5ec8a2906ce0d8c03b86c50e7e2674102870b0e2210d423c8715041e25b44b9888f042501de021830907022abc08e40658cd6067c434874f18e10186114837d07a60f341b38b6b03a9015e56a8939126e2ddc6ae8ad080832b3c00380df0dd500ee19f865109d1001e01d8007159e2b246d98c611215001e568800700ca2b4c02b8ac9007604040f58041159d015e5688ac9000e03445698065007609e456580a7159d001e56480430612040401d8ad10d7a29fc4e98ad300ca2b3c26389f100ee174c1bc8419017a2b2c41680cf000e24ec49c89370972309c6c38411118e085c3558dc711fa2abc1a8809710ae16bc38e816f0f7208445b5895700b60d9c610400795a2015c05e8acb019e00ec4168065159e01dc20c8ad306f2174c2638ac900860c2408086bd14fe274c3128b6b000e2dac0328acf00ee106456985d3020200ec56881eb098e2b2402183090d7a15e403080db073206cc69988c1079a0f7c30a406195a601942e98acf13e22b24184806101ae16bc55787cd146201fc42f406180ca2b4c56789f104ba15e456884c717b20d9c05e8acb11de00ec41683790ba62b24021830900c206bc3f88b3f01160acc3628263023602bc14c87431921018656588ef105a2b3c20c8ad114fe28c420585850b12166c678885f0a3606340d08a32800f2ecc3d58c0313c6001c06d8399023a00d41e68ba304c5001e3d484110612274c31287ab14622b3c2638bd906ca2b2c20c8ad306f2174c0f889f104ba018406b86e10b5e2cc43e681e700fe235c19c847f0906001a030c7ab159e10640f884c70612205c1f285ff0b12038c678833d04220d0450680b51486113403080b0817b3b947518e65159e01dc2438e790d0e00ec092805702022b440f58e290efa32641ad806508322b4c1bc85d3159207c44f884c71a2632346808c5106121af470a8a7f13a616b42878ef51b1a0aec04082711b9e2abc0f480bd182624f457686d306ae2c3408581090c4a24ec49c893716ee044c3d081a30822063c5f484e3084e09642378f07113a1cec5fd88ab104623f40bd885306ce2a7a089cacf098e2b240218d8715a60de464e8113051e0d9c1be821119623082089cacf08322b4c1bc84c71592010c5ec83d10c923274147837c82132b4c4f88ac901022abc20c85d304e20aec1bc81f1098e010c1848b6b17b2300c4f183650d22084409d8a0d07c6255203bc06515a62b3c4f884c71592010c184803b15a229fc4e9810112ba26ec5b88279159609542ea8109126e2ddc08b80770f561e840d18165118e085c0c786ad100630d41a8809710ae23cc2d7874f0f9a240203bc03b00ca2b4c0808ad1159e09e45658255021226ec4f884c71592010c1848a7f13a6327403b80d70dc2036c2d78aaf122a1f3452481130ead01de01d8b7100ca2b4c0808ad1159e09e45658255021224dc5bb893b13e2131c564804306121af44e9816b025216942c4807706ce2bfc0b288c702d22c2a03bcacf1b0e0954564830915a6255c1e8844b00ee0844045828f02de0f6c53a4117807625745688a7f16e20194569810104f22b2c12a8109126e2ddc461893b137627c42638ac900860c2435e89d316d62f641b3811701ae1b8406d85af155e24543e68a4913f2044c0ba411793e2131c5648043061205ac60189e304161a42089c18f068e30d46cc8a3282132b2458e81090dc205aa084c9bb12ba131c56480430612274c58e862515521b8447f8b6b17b227bc291410180ca2b4c1188ac880cb092c5698ad1007601940f583791592010c1848a7f13a62b3c263810101a2039426f83e7159620b434283bf173a0ecc0c887a9147a19046348b6b17b202a438f836308820834557866502360214084410180ae00ec12580651a023b947518ad103d61a1c0928e290efa39e47328acf090e32641ad84c715a60de435e8e151592010c77a8a7f13a636346898c8d0a1e16b46288101105a1a144778b9d07661ea451e866f0db62f64514811706ca08dc05e8c13127a2bb4369835706be1bc40e541019d4604cc609893d15da1b4c1ab835f161a0bb40858823071a22ac12c8bfb067e1cec27f4065959e131c56481b500860c24569803b15a229fc4e9824b06f201945698569072e0de426381b50aaa010c184803b15a2274c2ef8101124e1c1c17a8b970d1605f40bc837d050d04060408397098e06d42aa8043061200ec5688a7f13a636546c38a0f19ea0d9c5cb868b1a1605e41e18271014a05f454f83b30c822f5c2938a09106e) (ReplayFast.packedGroup 6 0x348416783b280832b440208a9103d5025e20a8ace80830104564405f887622944488b85042101065688acf00862b4c5488097036a017c09280410bc203c44de8717012a0c1425d8ae50e860bcc36289cc8083017c09280410172025c0da8305159e02540968acf00be04944988097036a126c098819b032a00044b386ef11c2237a098c931137a26b451589d3175504b6021890b098e046c0968acf098e010c0a28d5b071104b6179826682532aa441e8110824b010404b80df0b5e00044988be70dc226f44d68a5d132e2b3c2648ad110b228ac5d5404180be025c0da800515a62e94278816d063a06345688a4702e60914112830513a63464518812500d20bbc65e8331008104964988817144501060ca8040822f001c122865481d32244074405f812e14dc0da8ad3159e0e7402f85af1a45017e56784c7012e178405c85470a7614dc2a0804300be045c047830514b21edc08d8743137a1b1433a89dc80bf025c56780430a6e151c30681b515a602541ce84c700be0f3c092849b1215049629b85af1a45017e182805f00ba29c408ec5af0235045e569821106e21bcc098812d17520f52089c5330a5e10ba05cc097000e05dc0da83050bc2044c05c8b05159d02e60bb81b5060a2b4c08e88af017214cc29781f916a600dc08b411d848e05dc0da830515a604740da83050a6614bc12985190f9e224208ec7e503ee2c0c44880c704dd045e1bb8890822736dc05d80c90a6614bc28c410b978207e405c86f4818b031413d41098bee09da081cad30ad613c45164101991a352c17f836b036e03fe1568ca881ef0ebc3ef40f1882a12ec04a860d01be0c1407084d7101e1ed427881c7048a05c422982d91591038e38180b0819f00f425d8095062a1c5c55180b11012129c68f8504817b31c44f7869e816b152456640b1807a369a04ccac9062a010c2aa8d2313c61c640f94097974a2582043cac915be08742ac81f2804b0c145648ce70d1628d402181730aaa1c62002cad3000a15e42b48025124e0b845684025804a297c56980050ad215d42b1857915920c5404b837914c2010c04387fd142e288456687ab16d609245e18d2313c6300c1be809909920bd204cc3c9079a03dc1cc8403183616bc1c380890be6046c3a0805b01e21222043cad3000a15a449b893b1592010c0128a5f152215dc57c857900ae0c5404b8a55174a17844b08087098e2b3a043c087013221c458581a30ef226d41c8850b0a8608bc3484087897224ec030877506ce2b242ae89b50ffe1eac559827d050a2d3c2c680c514e5018656483cd06fa05dc4f181d10509009656980050ad215e45648a5514be2e941f183dd004a249c1708ad0804b370c021805712c20f341e9855d06ce1ffc5928ace800b297c5308005127600942708b5109461acc55486e10dba2b34564804307320e4c3e98aaf01620832012c5e115a62a441bc8057000a0094564831514be298405a803d010e00f449d831515a60de42cd84f709ea02f404480631912018205ecad309ee100a043c511010e0224031893b072a0182043c403010e02c205ac0051592025c5488a5f0bc2084405a85a10b16040c2fe40b592760c5456983790a220d0c21883970806021c03f8a310c4902c66f88d2280c30bd4264811b022200b4309402595920c545698b5302ee02d42c585a30ac21f3405980c5004a07e2002c0971522297c2f080bd000a018402b824915920c54569837901622b24569823115f102c64888b53016a13d42c58aaf050501865698ac906f200c41188af8800b2b2453084d3000a00f4030892719ca116c35986e10ae22b3a030cac9000a02f404b8a5514be370c00d837d007a015c4ab83cd06ce15743ff8b25159d001602b80bd15a62b241bc8a610bc202c4067806115a60de405e84e1012e178402b8ac90162033c108804306fa038c26f831514aa297c16380050d8a242c5674061924e1acc5678095083216f436a4005808600146e189dd00c217ec3a440e381ae036c6e1884b025a0f42067c249062a2b4c5a980b50b3630b2058c4df09a6138405e8ad31592025c1bc8a5f14c22a3c5448ba50bc236cc47386dd1386266411880431b862b443d289ab1b461c4c0f187d30e6219dc02580b107dd02f65d28960816b093c0448b530b162742058c7cd16a5029e56784bb02f5025e5698a9114c217845648097062a0de40378cc50e3a029c36286e11371029e2708057062a264c25c809717fe3134567409788322b3a045c0950636170c1404033800e00cc5664077910e1d745764057800e0982026cc99009901060c8887c800f001c02b80410c162b54306892701fe2b42032cbfd0d0e2fea02bcacf000e12fc56980410c162b5430680df15920c240218057082a0de42698ad114fe274c032882d11de1a144928b9d077e1ea436d866f147a261c238883519f22f62032cad306f2001c26983950082182c56a860d15a207ac24a89d314fe12fc0218d87082a0c2430285f915961cf404085df12aa305c190814d00ee15e40328b6b0b4e28843d487a1126e19e2032c04307b20194601407795a62b2c2ef84950c2a00c40c186f5055e0b745e0406586c62aba02bcac906122b3c00380410c162b5406f8ad109b63574121882d10722b2c04587ab0346260c0008331065a015c00380410c162b545648ad11aba))) (q (ReplayFast.packedGroup 6 0xfe70a84c707fa00fc49e88a515a23b945648aed117e2fa467a804c803b007400d801909be186a064c06f12ce25a440a8b2311ca02545698a9100d202a40208379174a17842bb82db0192131c63a8bc70e3a172a064c06f15a61b742bb8b23012a012c182813b06f217840b880c903022d4c0b6889104ca09a416982df05ca14b42e085c301fa28c41938521018e18fc3128877069a26140ad416d800e0c1456987d7030214b202cc05900ba1e5a093c1210dba269429881258dba2e9437c870310e225fa025cad3152201bc03480a906f21784567843b0da2239469a8703009501be5678305098e025403780db0072046c21d80a915a62a441bc85e10d8a23bc3a1804b9592012c47d8677013f277431d873680df2e945488121000a2b4409d80070bc22b4c02080a91a96363404f8acf1cca049c7728dd5017238a40818e151d4629440b684c70b8617044b4896716460de45648d01008605d468981a300de15e464e872117b20f7421f83be80df0ad406a84871cf232641ad868715a60de47148ef50e5601bc15a80d509be137464682b1037a314466782ff1826221c45586d317f60d5c092406f80de1c2401882370a0237bc0268ccf189505d65648043060a0de42bb8bf7034e31d4395861504221374324821d060105b656784c716462b3c04a8787089e33c40b68363112105b60038095060a160c0accb6b145604e66768060824f001c090800515a22b3c04a809f060a02a409d8ad3152201041bc8ba50bc21a543df8dd50172378426383631122274409c81270b5e3464564412780be049c3628acf000e0c14242829f15821bdc5eb822513322c2c38586ab0c41049e054813b15a601041bc821106fa00fc08d83cd005a2dac1f88a8309c232743d081268273001c04a830513a20a046f08363098e2b4c1bc81390b5e3464564413980be2aa4270806d04220df401f8159081d040e70a868700fa1df204fc121013e2b3c0818ad315220de42f0839d02da131c04a830501b6072401c834b0222046c219867708b61b143a1813882db22440b686e3159105b656984f10a8a2caa04fc09f159e0254081830501522b4c54883790bc20e742638ac9036a283c37180430d1613c42e38cf5078616bc62f811b069601ac1ef8472824f04843628d090e221c2c23c8871082236c204fcacf02ea2a4402080a915a615a41bc803109a2137400d801d110a34b477281211d46001c6a58d8d013e344c25e85e1159e05b42878127199e304c0a08e79090e00147328c9906b602540818e291dea116c63c81b700e6221c3698357161a2b246808277007a16fc032873b113a0e9428984c7062105d66ca8ac882072b440908acf012a01042f0854111e2273c29b8ad30ad20c14054813b06f22e9426380b902060064018803f07fa164c27084690af63362081c007012a0c1409d8a91174a17841088103048a01fc5c8828507662ffa081c211098e2a44569839d012a0c141bc85e10b5e040c591871d08f603a2081cad3073a16bc10883c3098e001c04a8305027601041bc8005174a178434a87bf16be017c20d86f70c2200e41a5811b0cee23bc362874300d62f5c398409f95a601042b480a902762a441bc8ba50bc2040c0ba8541139e2b3c63a80b9013e08420bacacf0bc22b4c1bc810303820e740a48c5e82e30c1456989cf0192091c581416d86f2323426f8ca3026a1902054cad1072e02a20a2cc511a0103260198ad3030214b406180c9050902a609d8a91174a04840028acf02da0ecc2438e6512763a8c0208e291cf23bd46ea8625015238544f2868700fa24f47728f05028205120b6c13b008202a40b681411baa385403e416d9dca05b41eb8e3d127605c435e8e1482e304840028acf012a131c548804109be121c73c8e651d462b4c1bc8e291dea178449e8aed009a3c0c78288a714022b2418a804302e227ec78284df09c204ec0028a8f15122e9431288ef145227944f386350db6097a0b8c21317d2139c2c040a982760484567893b151e2a245d28df10c4a015c5128ced07320e4c2638d4b1592340404a8315056a03540b88ac915a62a441bc85e109be23e432081b101522abc0dd4171991a06f46678c131b1a213c67589ab022222dc3898d9a82df001c4b0416d952204ec0908005159e121c732893b1d462b4c02083791c5239e477a8ba50bc21d040378dd51be2189470a8ced0d0e2d341c984c7127a2b241e48aed012a0c5421f804d1e0a1c344f289e704be27f43d481171ba216bc0acc02d0235055673c83a10da60d14243804d06ae067401d80650e7504860908ba512c10486568812100822a44269813b15a60de40028ba50bc2001c06f830511de0e540b680970e8211c40578acf097611fc2418d45012a17e4302849515be05645a48ac900862b940aa80ef13e60f0a0acc39514a2263c4c3898d02b21cb417c8bb282db0c2c567416b908200c4555412195a62a442f0837909a605ac238812101a62e9425f8961060a2b3c56480950086046a0b5c415159d05a618a8ac882cb35f456641598f521e8465e414d9c2a1a1c49e8acf1cca121c0a2caed009904ee4e98ad080db01b4615409f82920f0c0a586f7013e1dda099c0d103f904c656688e5016904b61bc8ca505ad049639d803a81e306f42db403b869e1e441c6803b04b102e656784c706ca) (q (ReplayFast.packedGroup 6 0x13541584025959e131a002cacf098e2b44567802502ba02ac0b48ac91a5605b408e80050aaa010c2c980430aaa0254003830301f60e5c1e54005959e05a4012815d023a2b240da80ab02da025400383031a4e349440e882113a61ae400289d3159204240da80ab02da02540038ad30606349c692881d104234b41b48b5d033208ac09d89270192044c2a0853b099e05340ef8d43160a2ab42f08435021a268c14485b308110016565800512a224945b68d4305fa29ec422884303be133c1db8535025105364dd8128819306d404a83030c1a037c17e842307060bec45187b5006e1bec06489bb027904765678ac90606001c04a8169004a0574055816d13a61ae408e8acf082a009208ecac90d7a010c4e98d271a4a20744108d2d02e208dc08e804312760e4c5a68df10c4a0f245148439076e28742d78128823b03ec1e581e11a862ab40a640fb887203ec50e8071023905c66c3836507ee13ca08acac90086274c68c8d2302e624946f88b051596361c2be40ab812a001c5698ac9060634ac69282490d6a16f4592842506fe077c0f081cf0b5e2b4405584c70d7a046c038811482bb0094567841915a904561cc8690815718242768d96804b001c5648303159e06745688acf012a001c5698ac9060608cc6938d250472009412485bd0156042408a84c302f502ae5678095098e1af44e9844f157e0602012cad102d22b3c04a800715920c0c6938d25103a08e40b6817106d200945688169159e02540ba823713a6249426383651a19009601280210f2a0aa469c8bf30c46170c0bc81df031e131c4e980090236043c57286b903ca1b1c23a897c804b2b3c2638ac9159e2b440b8818515a62d740da8095004a349c692823915922b3c0b48ad102da05c4003830306d2119c0c2815d15a62d7408481b5046e025411981130c06124422883610b5e02540038303190e1f9c20488f303ba0834582828b0405009601288590156080a0cecad50492131c0cdcacf0b7a02540bdc17b089e04ac55f823683332b241818d271a4a08e41588de30c06223428a418f95a605440358de30541044e0898a9282bb04240da80950606183406f82fd158a1fbc36e83311bc619b44dd86a902ba11aa0c2cacf13a6131c6ea8181846e2b3c5648d2b1a4a010c1b28b19181e1b020bacad102d200140b8816d000e2b241818acf0552274c5de417182d22b4456581710c46274c492417195962b440b4816d159e05c45678ac9000e16720b8c23713a6249426383651b7d05b6121823b029a1a320b4c169159e2c8c04a8007159209242de859d098e11340ad823682d3257456a413f959e1704140813f089d056e095817a81e303c40bd414d803a2b2a0a2c95d15a904ee56a868d176229ec21a413995aa20fc0548b6116bd04d656785bd0832113a093c4d117c9049636680bf127d048604a83050cae302c1b1805e81d316bc37b80e88233003400a8c5e82271b8436e82f081fb1eac60e40f1889e229455f896a81930c1406f81d3022103165b58138817f2b5400e8cb6815302a456a40bb95aa25a442486cc81732b2c2838d611a960b9c06a818501e102de37086dd0d2502a600e8dc0813f2b242aa8d22809702ec05b8b04807f00ac5668007060a0254529801d11de2b444e9809f13a6001c182809514a60074121823b16f61abc025896712d208540d1803f0821027e4e8862316f618ac3b884790c4a01145648b6b02ee2f2202cc9fd03320a8a01fc01d0ef200fc5ef402b80ae00ac4e98ad0805705a404a87a5003a20fc67f802b13a21f5c0378059196e364c56981130ad2145c2a284ef15a2027c44885c4813f085420882cb17bd01be05d80b704f500ae41f801d19fe1e940b4809500de015c6b289d1005627f40cc84b905462864034406f907e23943d2801d013e001c037409f812a20fc00e8cff013e274c568409f82d200ac4e887a5003a32dc04f8969107e05a43d2898b161604c45ef82df02f22aca04fca1900d101be4fe81990d920a8c42886ce80d32dac6768c43159101662d18595113d012e04a89d11aca22445b684b480830c54564403f82f20afa015c0bf018900760028ba512c100165678007012a0c1409d8ba500de00743df804b15a602a40028695005622444e884c700d201041bc80b91592045c02186f7041a03a44fa811b077a1c8c1be802d08c20fc2015c3631bc100760158927003900ae569812100de259c4b48815005623945d282db00d200fa00ec01d00de2394090896712d220545d282db000e352c25e8b23012a2b4c5488069060a3a8c02083791c52001473c8ef50bc2040c26385cb1a423b9438e8b690e1a0844564864d16f2014c6af8ccf10d62e1c0a686c30d1500fe36e89970e26242c564402b80de1b744b38b2311ca2b4c5488069015204ec02083790bc213844c2897b0ffa0fa433b8135013e04944858ac8803b01bc054813b15a601041bc801d005613844c2848080571d14696801900de239409086dd000e352c0648d13001612f473280951522121c5698069060a02a475180411c52001473c8ef5191a143c0a28ccf0a120c941648141007e01bc4b38969102a04ec569802b0af215a434e402b80de1b74472809515a62a440348305015201041bc85e1006200ac090806f15a601a4182845b00b100ae54182c7005600b404f81270231) (ReplayFast.packedGroup 6 0x162019c4d7159600cc0698315159e12ec04a82d901360134089897701421ada019cacf0752034c4668601062a12ec04a82d9159629f402680af1a2e044c2be80331422204c376821115a611dc0c18cc1090611fc0bf80370b31026e591809b01a60274053883f14d22b3c56584bb012a135c18a82d90141029e1868ad2813b026c04e809b16460ea456784bb101e1834028409d819e2b5204dc09b013a01441858ace813b0c34569409b809a02bc0e2809b061a2b4a04dc8e9131a263c4c38b2312ce25744238acf08b20dcc25d80950cde011418a8cef0e621bfc38b8d990162129c68b8210809b029c56a804d0136211c04e89870c3a104204ec09d159d02b62b483ac813b026c0538ad5106620fc5658243062a179c0268c5d075202b404d80a715aa2b444198095107e2b2c12183150bce12ec4248847009a317447486dd075226ec30e872d0e6611643d88677013a0004569856901560e0c106885d073636d4650852901620dec1088469025e320458c40ad89a610541368ad28137026c1858ace81371b7447480b4809b029c56a83a901a6135c026809b1596239441f801d01ea1ada04dc0a7009a026a050cacf012a0c540568ad519de0f0c0508211020e331c569409b8f8600cc5698b5d013500ce08284290f862b1418a80ad09ae034c56a8acf0976025416c811d159e0044000895d12d2263c14888150afa00cc6f2829d173d047608e8cef078602842b68450823b02b426b8ad50dda1adc569801d06ee1a92082c429062a135c0698ad5166a2b3c25d81ad012a284416c86ed020a25743b98ad2820b090c05684d715aa1a5435b8ad309f200741bb847d1622060c5a9848308fe05fc2af404d814e2b54082804d15a1044e56a8ad1009b188c0698a7f17c22b3c18a84bb082a2d546a4804d04d5041626b80d3014e2b541d48acb11ca20fc00e8ad10d1a03d64b38969131e2b3c40a8ddf1a89029e053830d15a5029e07a87a7014e2f0c2e240f58c0e2a5c56940a78c0e029c54b8ad2819f0ea43038be2814f2b2c0dc86070f861174567406f83720374460402380460c34569406782361d0c088402380462b2c1d587c305550146474879900cd00ce14285cd02e60f0c68a820d01ea2c62011c315159e025425d806f023a00cc5678095097601bc36e803d0036008c08981350fa20144053812b0b7a311c1b386b5107e00741d583150356239c08281f915a2155c35d8ad30bea13b42e98637039a21e4500812d0b72033a08ec0d305b101be5678033012a12ec08981350b7a0c541e189d10fae01bc2d18a4c82272b3c25d80510aaa18645688acf012a20fc00e89d316f604e462387d1020b0c540d585db04b5027606e8037062a02546398aa280a30eac591842b15aa076c05f8acb085a0aaa011c023061a2b4a011c02315962b44671883f1786007451d87e90cc1008e01188291a05008e1ca81050c0e12a424e84b100a2008c0198ad30ad6062c04e8ad512ba0c5453281430b9a2294108804d0dbe164467b410580a202745698023020a13b46618ad50286299464d410595a6155445c409d862a06ac04e8177146902760ff818680a32b4c04e83b10fc219dc02886dd031600cc00c8021062a007c59c86230552008c1cf8ad512ba076c2f185e50662353c55a409d855600cc18a890d02e60ee44ae80190042007c59c86230139008e019831507562b4c5ae83b912ba008c00c801f00422ce45688623013a2b4c0c58b5d0756083411089d30bc9008e5698b5d07560ee408e8ad316ba0eac1dc895d031615cc1d48a65022613e4581802315a6128424c804d0bca1b7a011cad306de008c1f9816b023e04142c88623062e28fa08ec11d024e02545674127807a0c5409384a70932167c28e8110824f006c1d48dac823b00cc1088a65083d027606c839b076a076c58385e50139045625084990ea2044408d80af0e8611aa089cad306de062c2ef8a4e821b006400f8021167103ee56a89d3017d02e65d58ac90aba06d469180b881c32b544e98de1015102e610a85af041a038438080af0db619c405c8ab481cb085407440c98fda2b3a05cc33111ce351a04ccacf06fe08f2026cb5f025636fa012c24902da2b52002cac9159e34ac6968ad3012a0f0c012813515aa013404c8ad1000a2c8c20a816d13a6249c05586f711e6269417a40ab95aa2d7468c845e813f1ec4315400595a60014012804d159e34b469583c3012a113c2e08ac9021206d418182331a4e349411c80430c5a027c5e385af023601ac093862e81332b24567804d021206d400280951a5a34ac1e18025026a001c56983031a4a2b44021862d013e31ac42c81dd023602646ce8bc7092e09a413980e90f6e01ac0a981511b0a18bc158867715d61b140b189590e61026656481b5013e010c2aa8ad5012a0c0c591841b0dee05b404c80fb153501360028acf012a34b469583c3004a04d456a848b1cf2001c6a584bd1dea2b4c56483031cca34040268acf012a34b469583c3004a04d456a86bd15a1013670a8ad1008618b417689d31dca02ac75181eb1c521a1c1bc8171020608dc5b4804d15da24f40648b23083605b455780fb022a0b3c074892501ca323405c40c9916a2ee45658d5f0152376c6c68c128157010c6968acf1a560f0c04a8303082a1b645728bc70b86170403581510c5e)))) (q (q (ReplayFast.packedGroup 6 0x2fc22b84e10b2e00c41e18211023e28fa098c1310175051e00e802b0422061c56880fb06ca32b2098cacf124e02e4569831506f215a40a38ad30ad205dc01581311595051e04a83971712051c1be82111506165c016874b154d02ee2aa804301762b3c02b831500562b2c0de85e682630de42ef8183139e1bd42a280c703f502ee6e1859281732b2456980b91596177c0c78009062a2b3c04a8ad117121e9408284e5148e015c4e181bd0fc605a40ac40b995a2041400e80fb015202ec093829503a62b44082801d017603ec093840d12622b3c5b08ad3031e0e740988ad5042a22444e980b883a7071c27289eb0e5d063e19d8ad0831b2b2418a8173117905be4418705021d058e44b816e819b015c1cc85bd15921ad41bf816315a502360218315159e004404a84c70d6a35aa041c24f0106033404685bd017a19fa050c09501422b5203ccacb00f2063a04cc2070412081200bc0d7002a0802008c011002e026208cc245000e0632009c01302322b320e8c305000e35920dfc9a510a9017e003805e814f06fc053844680c3015c03041cf8446350c56a4125803a04920e6c5e9159d072e02b853e81bb010c06e41018f3e040204fc01d013e2b520e3c01d0c6503f60da80fc82670c140994051959a014456a418b803a062a0c3c5bd030d07166848ad483870c1434541bd8476340a0ddc5bd16922b520dcc30515c906de2e9894f15a906c600e862a807f00fc56a40f7885203da0d6c00715b506860038a8a833f001c69c419d800e2de20cccbc31599033e1e780cf07a1063618186e680e7344c0db8072818b031456a402b80562b5204ec09d15a9062e32d8ad4830f33fc56a401d803a2b520c2c0a706e9060635e8ad482ff159c56a417d814e08fa0bdc72115a905d6053861682db029c2d5416b97a62b520b4c17d15a9058e05385a882bb346456a415b99de2b520a9ccb515a905460538ca6829b0ba456a4143963a2b5209dcb3115a904e63b88ad4826b281456a412f95262b52096c0a70fb904ae21e8ad4824f259c56a412193b62b5208ec96915a904565468ad48227210c56a4111908a2b52083c84915a904164e98ad481eb211c56a40b395a6100c059876281e317cc2664089860a022406b8110814f029c56740d998c62b22067c36718d9029e02b85bd012a2b2435183150832029c26380bd096a010c0698a5301b1031604a802b01422b2a053c4c700ae029c0628305012a294c2de8add04921064568813f089e02f455f821101be2b24351803d096a0df40f885af019e019c08d80ef026e00b406e800d040202bc698846b03d6138423183eb0d122b4a06fc0570dc21b1406740dd88062abc53a40c5818a090c4b040c5959a1b7402b8419012a16f456889d30ace2b2418a86a312c229a452d883f11c22b2c1688cfd1456031420184a3072a1dfc48b837915a503665668057012a00ac5658241083e2b22069ca6d0e35033e567809501e102fe26489a5066502f60ad844e814f02f456680a7159620fc4b040bd959e101c56940a7814e2b4a05ac9a1116d02c61be8a82814f08d4276824103de2b3a04ecacd107e026e472851e80df26ec247405d959e017c09083650a9a112202cc5511629013622c8ad480671b8436e86c508762b32011cae715a900260048acd06162b3a004c009013a2b544e98ad08013002402b81ff097e167c02e8243013a2b5441f8acb19aa188c5698b5d0afa211c3ed8367004623a404d804d015e0ea42f2829b031a060c108808f119e1ffc3d28033036a06e402c885d140e000431e8a988067008c004855515a615a401987a5013a2b5402e883f1596090c02680af097e167c0ff857d0536060c0c683150752010c1e688e90dba23dc578860d096212a42528525017a1854389832880b3015c18a84bf0086046c567868300b100ce00481ff097e167c569809d15aa017441f8acb04860134057857d0536060c108808f05422d742b483150aaa0ea402183cd006623a436e8cc309de1434033811b179e2f2c5eb813d00de0fa408a820c80bb2b4c00484bf0b3e015c2aa81ff013a23a436e809b0752209402e84f9017e1a5456586230ca6335202ec4c10c1a23da004c09d15aa00cc47486dd01360134057805d01be037425380a715a61e944b081670b8a070c5658cc116ba0ca4004885d1a0a000456886e90d722a640f185b080bb017456940a1862a05dc67787bf16a90176568805d013a2b545328315006623a436e809b009a02bc1d48819006e23040508677159e12ec03388690e622c4c27083790786190467786be80bb2b3c04e8ad514ca013405784bb00ba090c0e1883f108e1a0c565853516ba083400080b108b1017604e8ad50dba026c02680af0d1a178400e8acb16ba0e0c3e0805d041a183400089910d5a0c3a058c65906e5029e423836c813b027405380b1107e2b2c5ae8ad28163029c27e809d0486181c2dd8ad2814f027405380d901ba12ac42e804d0386000440a860704862f0c05885bd159d02c627d822d15ee171456540a78c0e0ea421584bf171502860dc8034813b2f0c4b0405d875201741d484991715017625f84b280b31f6c0ff855500860d8c1e785ef041a01740b98aac806700cc1868ad280670ea456784bb0066181c210880e80672b3c20a809b006620fc00e8cb7159e12ec1d4880f0c1a) (q (ReplayFast.packedGroup 6 0x1ad418a803d06762b342d7890b08120cc4133403d86760662017c0af08d61cdc270867708c63742014c05715a21ad418a8095098e010c2d7811b00ce00b406e82b3015e013c235402780ae0c5462686b5012a131c0218acd165603c42d785ff023604dc02d80ef15be15640f9401f80ae0c545678095098e010c3d5803d0b7a004435a805100ae2b3c01e86b5002216f46a5801f1a2612f418a80951c2a01f426380431cca009c49d8029005e0dfc126820d039a03cc05e819b01062b447728211191a0c640018d010a1e38a46d08c51199e03341ca8ef50a120c941758ea3127a362c6758aed05fe22ac19b80a7030a24d40268bae804f015c567803d0d6a16f418a84c700860114013802f06fe09340e6804080a32b3412481d103662abc2d78ad101120dfc4fb81cd0106046c1598c1d017a2f2c44180af04221b14235802d009f13842318dd0809b05bc037404580ae16f418a8095098e010c485811b17e201c44e8804199ba0df40eb83ce807b2b3c01e803f99d6002201ecacd00822b3c2638acd007e00f40d781b306c61bdc3244041955e2b3c566803f007a06bc0d9801501d100f656880fd0062041402184c702e206bc0d98315012a08444ab8363112216bc01e811a807f2b340d781b3000a363402b8d4b003e344c25e8315159e025426380431c2a399449d8ef515a2041407e83951c52340475181710062100c1c98103056a3b9406980891bde323466786c50286314460982ff127a03a4040883b1abe055201ec05715a2041402184c702e21eac18a809502b208441be8c9d005a2a0a018c19d007e2b2a017cacf012a16f412689d0803f069c56681a9034a1eac02b8acf19d600242de837f049a33740eb8057062a2b3c04a8acd19d600242de89d1098e02f4008804301a62b4c02b8ad1062a2b3c04a8acd19d600242de84c7017a0a7c5668acf00ae33ac00485d3062a02542de89d10422131c021876706f20184441804f0fc61fec14b89dd193d005e1b5867d1b16001434d400995a22b2405c801f0012005c01e804500ae01041ca810515a600c456781450172007c00b803d0012011402b8041008612fc1ca810515a60254031895717420ff41b18b6b0ab2156c0178939126e2bf4026862300a22d540b9885d023600b415284d9081d018e0048017007a007c0228395097e015c0208105028a031404a86b919c6010c2be821100a2090c07a810700c60da45de8aad01162c2c5b58bd9144a04540b983cd06c60fec42e8c4f0236026403c88b702cd018e07a810716161892018c4d30bbe00c44c68097159e031430a8dbd0f4a26d2018cad30bbe0de402181050ffa00c40c181770dea042c06387ab00d22862018c4d306f20e5401885df097e084430a808f014a12ac694807b0235014604a87bf04fe08ec4b04045820a375201ec0b915a20414569801f159200f43fe8696807b24ec49383f7096e2b3a00bc009002e2b2201bc0670279002600f8009159100be50c8b9b1441007e00f8ac880570e5c058401f81721e9400f802b00ae010c18a8017159e131c04a8ad1020a05c401b811d028a049c591803d048603d40ad804d161628f45d98ad316d615e41f383790bbe05a45db88e90cde0df40ac802f038a05bc398403d824e047404a84c7002e0c543d28051008a06743314037803e00ac00b8acf15a204143d28da3006e24ec49c8937009a2bf434687bf03da00f450f8a4502fe25c46d9890b116e02d44d98998806f007c3d28acf15a204146d181e7132a2ecc3128a4500c602e4015801f159e131c56881050c4a2f645b5899315a61ff400b80570142010c0b88095062a1e94121803702b20df41088379036e00ba031c68d0d2a07b44be88db11620b5405a890a80a31e940c988e912e2236416a870f1a3901160a28b23012a131c02187a5017234f41128ad306f2177c0b48bb711d201444b8837d05aa02042e58403005a190c0bd403d898e2dac0e58662805f13846e8802d005e046c05989bb00c5005e3d280b9159602745698acf1b66103400e83150086131c04a8ad1007e061c08d810501c2045c0548b6d06c622d41bc8d9d179600b46e880dd08c2003400b402b803e1e940b58ad0803f00ac01e8acf008a2b3c01580910032007c591809302d2177c56940939596007420681871b390116350804509c2007c00c8ad313760f0c34c4045959603ec568403d8056008400f8019072e00f45918acf077a2b4431185c10b8604140548acb02d2163c2ee814f044d00f60158acf00ae0e5c5078ad1020a03ec5658037037606f43ca403785520c54049801f0032090c09a8153177a138421f84390bc226ec313402b959e00ac0a28037025e00aa01bc0570aaa131c0218ad10b260414062402b8f4a02ec4938acf00560114579803d006e02fc121805701ea103456585e715a6177c5ae86f711aa18c469e8ce4817f1e9456981471596198c0ce808116ba08440c48b0306b900ae05d8acf0f4a02e409885330a9e14dc29c852f0aa62b440828ad306f200ac05c8ad306f22b3c07a840d177e2b2c4e786f3062a02541f38493164634f4474826d0cde138422b8731197e13246b8816e8057311401587a5188a02e45698379159e177c59389cf0926058c474866316460b5411d876f0e7a0da46f1402b9596007404e802b01522db46d9862317c2) (ReplayFast.packedGroup 6 0x63402181c319ce28d41cb803500b601e46ce80c9078609a43a3862d002901ae02081a3148e1cd2017cacf00062b2408481b5012a013c0048b23060a131c04b818d0086070c6738a3510b200d4647889300b6367406483c30b8209a4035862d14860e5c2f5815f1835002e0048d8d000e352c00582c5000a03b40a084cb1c2a126c017403b9646028401d803f81a22b3c263809500060c1456481b500860b640e187b7019100ee680800d191a143c68980a91cca00246c680a1000e352c0028d5f1596314434d801700ee08642628c79006100be63c8100801b2b2400180a1007e180c057817702e62b3c0018ac90212070404a8b23060a131c04b87bd00862f1c017849706c6003401d409b87ea3bd4043889d01360d52057cd6f000500fe0018d6f0142000c0e0800916462b240b98177159e025400184c70f7a00fc1e182691996306a054cacf0142029e185800280631d6c07f803081430024566408d832a19bc04640098dba002204fc56906f2165a04ec5df15a5026e322808281332744256409797522c8c69040098052002200ac0290029004e0148012812700a404f40238052008a048c0290315023e0148124803b00a400e408d80520c4c56a408980521a32043c02904ad020e01483a480fb00a44e98ad480f700a40e740798052274c56a407380520532037c029028501a6014813a80c700a44924061805204e202bc0290cb90156014812a80a700a4093405180520482027c02902890136014811c808f00a4089404580520442020c029020900f62688c8f09d5005e6a5886b002e0bfc6ba8d771a5a226c161402980522b340018ad3080e2b3a014cacf00062b4c276803d0b7a05d40b682430dba00a201fcac903562b3c04a804304361ef46ce403d80062b2c0be8ace805b0c7c1f9402b912a011a00dc01b005a00aa00fc4e1003e1c9a01dc5af006900a60148acc806b0254263811a806317b42578aca804f3994567848700a9007e1fe83ec802724dc009818a80072b2400f8acf004e2b341248ad1000619ec6ea4027803e2b3c001802704922b4433d8dd4804f2b3c001801f0dba10642de8ad11baa009c3d288e50a3e090c33d40279596090427c802680531e9404d402782a22b4a00fcad10302000a009c1970322071a008c4c9134a202a006cc8f1126021a001c011159e00fc5668acf098e010c0098d8700ae00440148ad1020a009c18a809500060d8c1e583d30f36255c2ad837d07f200bc0188acb034215f46f18bbd0bc215fa001cacd159e131c02180131b0e003400f8057002200a45688105004e0c5404a803d159a2b3c26380430026361c006802900222b440828027003e015c18a8095034200d470a807d1b1a015c6a5801f0d1e323417380d5159e00445688029001a131c02180131b0e2b3400183150eee0cac0b98aad0dfa2b4a001c50f199e304c0768507020a3b943438027062a02547328225001e19540ae81730232170c5188aad0c4a000c4ab8ba1127224c449b843f0ab234f40d88e291d1a358449e8ef510d62bb41b583c711562fec31c83450076260c0dc816502c20a9201dce6515da2b3c5fd8639118e3a8c0538357126a00ec39d804d186d00d61068b2b0b5e00d408d8409138215f459d80e702c205e404586231236033a01ecacb003a005432a8173030e28c409c862480632b3c04a801d124a2ef43118964805f2c8c3244015841a16bc10a8035023606c4108862300e1004e006801f00222b4408283151276100c0b98a310c4900360088acf15a20414263804302e22b3c20d80270052010c56784c7002200fc5668057012a0c5400a80d70236007c009800d1a8e05840738701027e01ac108805b02ae07cc2ac8bf4805300445678029048e00fc566402984862b440088029048a08ec2018acb003a1abc008802904762b2c00e8245003e2b3c5688243020a009c04a8b2316f612d46ce88910b5e00d2014c011159a00fc567402780222b3c018803f1599004602b8acf0b7a0c5404a804113a2015c56785bd062a3134013805700222b3c2de801f012a131c01e808d0712106405e4027804e2adc03a402780ae2b3c18a8c4d0d6a00442de8095098e010c1be8027033210845e1840510ba0e543d2844f027e242c08d83cf026e03bc2ac88e915be17c45698ab10b9e04b2013cacf08320df470a807d1b4203cc02b8acf15a21ad400885bd003e0c5404a84c70086113c05e813f110a034c10880df004e1e9447480290826038c0178acf098e015c04a8315003e00442de844f027e009c3d280290826038c35a8043008a2b3c00f8057002216f404a84c7089e0c5409f80270f4a00a42098d8b1a96323417380d503363a8c7148ad100863854732804f0cf6014463c80f900a61c4c10f8d01199e344c6098c51127a0bfc57688ab066e01844b782b880c33bd40c240519c2a015c6a58c8d05ce03543cf8ccf182624f4567801f002216f404a84c7089e0c5409f80271d463b945688e6500a235e40378acb1ac22fa4283886b06d622ac77a80a680a3399470a80571a96323417380d50f3e333c609893d15da2b3c00f80110b7a0254263844f062a04fc01388e91d4639e41d08ad31dea174c4bd81850e6201cc6d48876809f11ac27089bb0c9e2b4a022c11b056600b45f7404184922fc4566890b0f4a0b8a01ec05715a2))) (q (q (ReplayFast.packedGroup 5 0xadc0058acf098e105c5dd400b8b5e02142a580130a9a264c270801f19260b04242803d0579000601886e101420c1400586db0dae2b2c568809317c21b1400680010c96001c3118acf171a04a402482510131000600280a1060a002c5688003016e0c8c36d8acb001a002437081f5003a022402a80010dae024c311800717c227440d68acf0bee180c362893b1246131c15b805c80171b6c36b800d159600741218022800b002c56880031596003400e8089008a011c6af80a1000e352c00b8c8d0a1e21ac4778d13006200246c6800515920dac0808d7718f2216c36281bf0ba209d46ca8ace8017399456980a115a200c45658015003a2b3c182800d004a010403d8007177a03040018089008a024402383970ad2002c55486b10036138417b837d056e0f6c2ec806c80372b2c018800d0122005c4778aa904ce027a005c00d00622b2c00e8ad10112011404882f5008e002c4a588d90002006a005cacb003a2b440188acf01420c140068025008201ec0038bbd0182015c5f08623001236346a58017191a0b9c06a850f0fd6304c70a8503001600c40508007002e2b44565800d003a015c5f08623159e0224022809111c2011c0128305137602343588069077622941288098801709444428ea30da60d5c5698003073a344c6af886b0016009c772835b0112011404888e118f2017c32386e117ce264c71488ad09c20e5c39d80ad0135006e565801d159e0284182800d004a010403d8007177a030402b8be10c460224022809111c2000c6f08251078a017c0878be700e2006c04c4015800617dc00a4031800602841858ace802f005c00680a1000e0c145678095005627440128ad080570034565801d0c46015c5684017959e131c050809501a200341828acb003a005c2e4836515a2378402b401781422b3c263813300862b2200ac003159e0c1402c400d8142001c6a583051abe00246c68acf012a003425e80151826333c6ed850f091a2c6c64680d1098e025c2e44015802a0284591803e802b0284568804d00a600bc03580a9009e3a8c56780150e760134050800715a22b2c02d86230126003401780051a26340415a8def1abe00246c68c8d18a2005c6a5869b1cca38a40328031069231e200ac0a9009a2b3c050800715a22b2c02d86230126005477286e1001a00bc027803b0da63a8c1ab8e791cca121c6898d5f1a96001468082b51bde21ac0058c9906b232340048d8d00a62b4c1fa81a300d60d243348ef5010e38a463c889d06aa020c051802b1269016e591801501422b2456781170b5e025425a40158006028456481b5159e001c568809516460c1456584c7012e) (ReplayFast.packedGroup 4 0x18a4106400d80022b3411d82fd01d60d8c07b400b80022b4c0048acd0102001418581890ad20de44e7865f00de264c27089bd0c820294016400580020024566800500062b3c04a8081130a262c026893b04760c145858225098e2b4c1ce85af130208343498b41007200da002cacf000600040048acd060a001c11d8369000a24ec29d89270a7a14bc177856f162a0c841138ac8800b2b440008009159a001c11d8305159e025400282a700960a14061809d1b1e2b4a002c009159a2b3c493893b000a000c00083050102342a002c009159a0014000800704760c140868623003a018c04484f900a234ec02a814b01c90016001800100122b34003823b060a04343118485098e18b400285e100ad001600080070b1e053c15480a5019608ec045819f004200641828369098e20142bf807f065e03a401c85ea8003000c0008031001a2af40008005006200340508305000e2b2c00e857302920e5c0058ad1004a010402b8013159e188c5f08993177a274400f86f700e9004e0068acb1426004a005cad101422b3c04a8acb001a00740448245001617dc3018397000200c4030802b132606b415b809f15a5002e1cb8005014215cc0e08001006200240068007060a2b2c568807d004a018c04782ef0c462f840398acf002a0cd44e881ad098e)) (q (ReplayFast.packedGroup 3 0xe9c22288a8801b0024566802e80170004002800300122b3411d83050d262c8c04a8ad30bbe131c019834b007200d40338122800b2b4400080050bbe2b4a002c001008200245668007001a0aa40408095000a08ec182800f00160032007c4c70c4a2dac06c840302b1002e0008009159a020411d830500161a4c144838511e2088400781c90e7100360008009159a08ec5698041000a001c18280950502000c0058081031200341bc8011087210fc46b8ced0251004600280090006003417a8ac90002002456680810476004401480aa80231d4c50785410022004a005c00115a6002456680810dc2036c581800a8027) (ReplayFast.packedGroup 2 0x2b3c001800515a600040048acd01b60204581839d0ad234ec2d7400595a200040028053009a068c0058ad3001a0024566808100062c0c2ef823b060a1a4c0278b23000e0254020806b14561cd4394851b10be029c0c489cf06f234ec6ec8289051a083422d82811ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840081000000000900080000000000000100080a0000020000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840081000000000900080000000000000100080a0000020000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840081000000000900080000000000000100080a0000020000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 77, 79, 87, 100, 159, 172, 175, 212, 219, 230, 235, 250] 0x4000840081000000000900080000000000000100080a0000020000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
