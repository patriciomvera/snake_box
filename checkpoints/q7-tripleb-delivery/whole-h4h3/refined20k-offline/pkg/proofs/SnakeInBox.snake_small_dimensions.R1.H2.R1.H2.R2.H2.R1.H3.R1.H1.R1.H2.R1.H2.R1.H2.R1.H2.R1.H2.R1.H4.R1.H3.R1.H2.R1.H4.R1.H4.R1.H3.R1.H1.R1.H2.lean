import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xecdd2254)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da394628a5)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd85a9248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb956b236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf05d9256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e18d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12689c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x79072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2022043f87d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d53a8)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1d439833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1101f7)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeddd4254)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1662ac51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd95ab248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722844c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf15db256)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xca58d240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf95eb25a)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe9dcc252)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2022043f861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1318b2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b3364)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6604c)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c69897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639471863)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbd5732e4)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x130830)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d4568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4a88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x106605262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe618c29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc658523e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf4de2258)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x10617b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd8daa248)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf0dda256)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe3dc037e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x10f18d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf8dea25a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f879) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba15426845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124818)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b324a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x5b036)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfb5ef25c)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeb5cf252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1181f7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xee5d5254)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb224a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x105163) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1a233c668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea5cd252)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd259d338)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd7da8248)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12b8a6)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba354668c5)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe35bf37c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12681c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb0d5a2b2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678cb)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0x121892)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d88d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf025c)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x106e06262)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157e4a7891f1329157635f854e8ab31bcc37c89bc8aaf1f3452a87d08aa7250c4d84551915222ac178454f8fb61f5417f454d8ee6249c3e4454b8bba26922a4c4ab0915151e418883505fd15162f089a48a870afc177453d935612ac04481f28a5f047c09082f28a5b12b4245451d8ff21ff4178449d89160ca6195832905dd0c7624e868286330c7418c82ee8a3326941d5851780ea038228ac9a5075601ec070451386420c7c17745119c4238c2232c4651925143e2328c908a1b1194647450b88ca3232284c46519150dce1b98ba68a0f0dcc5d2450586e62e8a281c373174114061b98b9e87830f045cc44ff87822e5a27ec3c1172913ee1e08b9289f30f045c843cf879e2dea27bc3cf16f113d61e78b7689e70f3c5ba44f1879e2dca276c00b16d513ae2078b1489cf103c58944e5881e2c42268c40f161d13261e68af287d70fac57144c587d62b821f9c3f315a9107e1f98ad2875b2b1420f83ad156d130e20f8ab28983268c29e44bf933e14ba25ec84f14ba214a25dc08f078a044225cc80b10f62132242c5b30dc511f619382ee88e717fc30089bc88db26bc39588e3119111ae39588e30ea9119e18285631006156a232cc8700023222225c6ad0d5e1ac435982ff0fe61fd44de4449836e269a223c1110052045a221c07500dd10ce45688af05e10fe65758aed07d315bc4d443cf96de0c245b843c1971a2e3c0aac155134d0e5e5be89f516fd0e365d48bab030e269a1b9cb9b06622e720eccb5b16b22cbc4f88b3081df03bc5a2400b80162d545a2834f0016100c2078b5503b22c1458a8b270016103c1e68b5503b22d5c59e8b3f165e2cc45918b1308662c0a1a7cb1913de2c6a0eccb4515f6278c57e400b888607642078b1708062c241fc8af907d62ba41c68373072e0f041e7834f001638bc7168a788017002c543434f869e2a521e7c3cf153d0f061e08aac872f0e5c55e437386e62b321c6c3e915b507662078403079a0fac1f98b2b165a2c6458d8b15160a2c1c57d8af515c62b5422383ad071a2ad455b8ab1154a07645514447958a03f455f4443881e100c1e68b4116862cbc5988431164e2c54583843395e62bac4ef8aec88632cc45978b1913d62c6a20fc41f15420c0c551441f871a2a92207cb0b06162c32201c3cd07f22bda1e6c403081e0f341d6838d158e2b245608ab5156e2ac455281d31545103e1f98ad688070fac57243f987f20fcc1f48ad887f30fac57343f3959e000c56843eb95ba0c1456f43e986e60f345654373872e0dcc55d439787820e5c55543c1879e0f0454e43cf879e0fa47168e2b14ed0fa60058a84879f0d3c54943cd86e60eb455c4373872e0dcc554439787820e5c54d43c187820f347158e2914e90f360058a8287830d3c54843ad86e60e345534373872e0dcc54c4397872e0eb47148e2714e50eb60058a80872f0d3c547438d86e62a5c1c683971c4a388c5374397801629f21c6c34f15150dce1b9838d1c4e3894538438d801629fa1b9ca8d069f2684544400b933a29ea004c0091456002a1a6c0091452002a1a5c009144e002a1a4c009144a002a19cc0091442002a003c0091412002a002c005139a001a198c0051396001a185c0051392001a001c005138e001a000c001138a000a184c0011386000a182c0011382000a181c001137e000a17fc9a3133e26e2179c9a1133a26da178c99f134626d2177c99d134226ca176c99900150bae4cb800a85d3263400542d9925a002a16bc88b00150b563a9800685631d4400342af8e9e001a156c74d000d0aae38d800285531c5400542a78e26002a152c63d000d0a8e31d8006854318e4003429f8c6e001a143c635000d09e6319800684ef185400142758c26000a139c611000509c62ca800684df164c003426d8b22001a135c58f000d09a62c4800684cf156400142658aae000a131c551000d094e2a780068497153400342138a96001a106c547000d07e62a2800683ef146400141f18a2e000a0f5c51500050766289800283a7144400141b5800e143400241b3800e142c00241b1800e1424002419b800e141c002418b80061414000416b8006140c0004169800614040004167800613fc0004165800613f40004163800613ec0004161801213e4005415f89da00220aec4e50011056e262800882b312e4004415788ca00220a1c3cf001104f61e6800882770ac40024139855e001209bc2ad000904d6155800482530aa4002410b854a0012082c2a300090406150800481ff0a7c00240fb84f2000207bc27500010356139800081a709b400440a584d20022051c265001102861318008813f05a4002409d82ce001204dc165000902660b18004812f057c002409582ba0012049c15b0009020e0ac800480ff04ec000407782720002038c0a5000901b6051800480d702840024069813e0012033c09d0009019604d800480c70264002405f812e001202ec0950009016e049800480b301ac000405780d20002022c0670001010e03280008077017c002402d80b60012015c059000900a602b8004804f00b4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc03046178612185a0fac1f5135507ee0fd89aa919323244d748cb919626ba466c8cd135d236e1a6899491b3250c4d840098012266a461c93d13611a0e34189a8913b230c4d7455b928a26c227ac941136113be49f89b0891b12344d844e5860a156a210c00909dd0fce210842713750d3e52c879c816313d40588b6316b62d641a780b116c607645ac8b5b16ca17f45a28b49166a0fcc58c80c716350d3e09389a4816322742728b45069e236444e80b107e62cdc58e84d10c060fe4262841f1036130c55789d31561236644e89a516622cd405883f2869f2cbc59a834f07e502c658c80b11635234e12882388e0734e43818d3a918b0b2416782ee880712c40a984029183030c05f82ee917f2694374856d0a9522ee4268a5910a522d64d38147038a0702455c25d009a0442454c8810eb21f42453c00909ae13ba40dc81b158513962728b4c8fe71fcc6fa48a58fe637ca44ec4e5169d0fe61fc8aee8c07180c57f488d9356023c12e81f2911726a42b5888993521ac4343488798621ad46194871935226f42dc86b30d0d20de69c88371a75216e12d83c90be2044a425c8690e1a213c3b282f09093111c1794845800a0bca41fcc6d04b631aa41dcc3f188230c46198c25140e307241cccf90fba33ea34fc69f1355037e4d280e113ce037a419c153083520c64888784905f0e841d8859509791ca62a7872905fd1e5e06284dd047106fe0df89a68ea3053c4d345b9929e252c4de45658aca15844d283a101c115262a489b08a6312c40f9451b88ae05cc21d44ed8c86192417844e7932214c2264c1e903ce0bba218c24b04c61e5a207c64b0c9a0bc2201c45d0ea10f3e181851a879b1d6c48787a0878326a43458a410d0d0e5e4d489530c421a0a1b9c6af0d45046e40187ff05e103be08a89e1023503b61b58367137503364288a611099002e1cb882f06e60f041f58b8b079e139c264800b079a100c2078b6b16b22db458c843101da2c6c58c8b5b16b22bac57680cd0b722692076caf3160e03bc58c8b5901da2bea077cb1516062c4c5948b3d01de2d42264c4c9164613b40ec8b3889cf13b40ec84e7167a2d4c0058b6c905f0e345da4397978e2f144178397176d20be1f58b8709fe141c27bc38d17650fae27b882f09ca2d4c1f584e7167d20be5b484e5169a2d145b38b5b13e62d62272c3eb16762ce421883f3875a2c7a1f5c3ad09922c921d6c4e5105e20c41f583f310360eb2418c3f915e120be3018b0090372afc02a8ac0902f31e40038c7a902332cc0028cb4900f33043bc8cc28ffb359c1e48d648feb26bc6e3891d1b891fce4d78df10e9637ba3f5ce11069a384a275ce190012386a273c4c9165213ac30184031609132627387eb07f213223f5c60316050fe65758aed07f201ec4d247e7994e0a7465241f383e626aa3f2c59505e21da442647e19352254c31386828fbf269c22987bf0ae21f2e0a481c5037d1efe4d381c9009215ba301cafb01222bf20ddcb5916b6181430182fe836f1d9443485230f31020e4d381b7010606ea3dec52910d218423dac2ff06160bca3cac8690a521d7c3cc47939362254c33089428f130a54164827a8e531ca43d047558eaa24cc24a47878d621abc2a747859202297c47d477b8d1226a2364c6270d1110966d484251b551b0636286c10ba11a0634089a88d8b1b14364854e8ee70c3418382f28ee3021c179447d864611f20fec1fd13551d563a589ae892312444d8475386b204141af47518536104a3a7c17b0882068a3a6c89911360bc23a5c96313511cee2fb82fe8bbf177c4d247378ed61dc4178405580aa269a05bc0b3016e0bba39ac3e307c20bba399c43d087e26ea396c1cd134d1c9e46289ae8e3b36a44738daa8e3723e444e89ae8e2f09540b78572882f10744fc8416829726ac0a5820703e91c5643b887f13791c4e40a85b51099182630386091379165640a85948e2325e42c489aa8e1f1d7c178470d90261d7c427470b8b4620544274703907620e417f46ed93ee06f2349c8a7114a0bc2196c32d064a167c34946db8ec21e62367cbe317f11b3644088588bf725ac2fd463790d218da361c9a7038227e42b746bf8ba21e6a355c25502351aa6320861f8c3e185a1a4cdd90692376a31cc8690c711a66500822e8d2f093c2f046938eb22152346cd3906de34ea33bc3130921195e68b8d248ca735c419c8d728c6b37ec31a465184aa045231ec3d30915124e50d84928c771aa44d546398eb2177231bc5a90eb22142307c60f1c0918d63078e028c671d8c3cc462d855e0b543cb4623934e10241ff81bc8c3b1ed43d7879a8c331cc44d7461592da26f2309c9a708ae15ba308c79914ae1e5a307cdff06963802300c8690bb917fe26f88690eb217722fdc9731379172e2e589a48bf3191c48045ef8b4617622f0c1df045907060e089a68bbb167c2eac88110a1174e138828705fd17463eb87d91379172e2ec8a370bad171e3e58a570f91170e4d286ef0b15170620c8a0f08351666405887b10ad165640982f08b271d6c47e45918ec623f2263c34b098d163e12a82368b1b123c4d8458b934a21a42d485d885770aec15a82ee8b13269c0a984530891150e16285428b0f0c24336861d0c2d16160a984128b0726c4336857592aa24fa2b9c237140a08c22b8c36d06d20bca2b7c1bb134d) (ReplayFast.packedGroup 6 0x1b8a510c0b50172271244ec62511da227250fc4a90966230a50ec9290011286e0ef81d48d73248c48489028d6f153c35c86b6942b148c1e74a13877a02bc1cc46418c8a190417848b18a4a0f3a1efc8b107be26c2508c14f07a1283e0a984b108061f443e6829d08be104a504c3310ae1280e2d989a50dd217d42b388690a9526fe46089be93ef26bc46688cb0e56189417f42af91960abc39349f58f0e153c4f9c6250d0927c6391871e93df1b9c32386e293d715dc358863b14861a920eac0bb1371073e0e781d50ae127a647188e505fd0f661ec83d3135e278e4a984ee93c30fa44d241fd935607ec4f281fc8ddb269c376856e93bf191c488890493b70a0413d49d3806602e40b888de93a30a6413d49cd80fe01dc24549cb8dc6077c38289aa939326c4256848b03ca078c17749c7838a07242b849c587ba0f6c177419f833e27ec0d049c3838a072417949c1818a26fe1de83989373093c11e816f047126de3a589ae9063191c41849b5806a062446f41518e861d1422983d702a126ce2d684e493270b4416982ee9323227c45082f08d6f174435b854e928b227c37cc7410e3d157e3468d42869b219c1a686f90abd03a64d280e913ba038a0a8c4b102a2104a49cc07901c924de6c58d9a8a1736046ae850a926734f46a649319a3634ba497cd1b1a5524b667e8d10898b1314674483f99aa33a240bccd519dd201e40b8806902330dc62547f5986e31423f9c44318411fae6058c208fcf302c613438d871a2fe2059c0b317a91ed65dd8bd48d5302cc5e7467997762f3a284c4fb107e33fa27dc4c5102233aa262c679098a13ec2848c9c8cf31f9c66b44c58a26131449c8c628a27140449b8c4c8a0313e44998c3889f3110c4988c228887110c4978c0c88870e344968bfa871b0e342808be4871b02cc27c8bd0861b0c140098513088502ce278838d177900be007800d0606013c15d802e80df0c14059807503ba01ba183c30d0fc61fb418387b48c1b0c2445086790d5115064c98540896f264430643e7896e0f9a1d6c3ad1289107e1d68b49083e1fd45b044f1875a13c43f58b4a86930d243f949418692250249ec93d128126b66d38db6934736946db49a19b4e36d24cfcda51b6926766c38d969337361c6ca49999aaa143a4cbcd371a91265669a8d48931f34dc6a3498d9a6a351a4c5cd171a4d262667a8d08930f33dc684498599ea342a4c1ccf71a1525ee2828ce088cb315c232496f98b211924b3cc2f188525966168c4292c730bc62249599802305a005c00b17e1252e0058bee928b2d2427843ad928a0eb45904945963a2cda275ce0909d5141e70384ea89ff382470644f79c0e3832058c0b117b1130e0588bd6801702c40058bda87d7130c5df40b1928a13dc28384ff01620fac5c4494589862f0a4a1c4c3178113ae70584ea8c1f37f430747f39bda1fca4a0cdeb0fe522966f488a4927f379c45243499b860d2249ecdc10691206e6df881a8ffb36f440d46039b76180a287cd630a1d14366b0850c8ca7357c32987fd1ad5194e3298d76907f339c408c7e719a5141665185048a07328428144fd993e13f2403cc9b09f51f9e2848807102232643f38ca89023204465b4807900e3312232cc6908c913ce63384f289a33194268481798c21312284c9390a12205c62f883f18dd205e40b8c7c9273312449bcc351267307c498cc09125f2fdc496cbe10a032f3427cc38d177113c65af841e871b1fd41c6850109f22e045ae84f0871b0e345d647f5968e1fae58e8b3287f32ac41fc4511955e0fe2275c51109d61fac70b44eb89d6387a288c5110fea1fac70a47f589d638721a4c3491bae1fd46e643498692378240dc81b1baa1fd46e5481b8692377a301c6031ba61fd46e4460386923772287c50f0ffa35ba287c6531af5143628687fd1ad914363298d788a17142c3fe8d688a17194c6ba45058a0a142c3f38cb08a17204465f4505900e3332281c5030a0a1f9c6574505902232f2281c807199513f627e85030fce32b2281c811197513f64038cc889f713ec27e87e7195513f64088cb889f7201c663446588ca13ec41f8c7689f7205c64244f38a1e13cc41f8c7489e7205c64144d18a1a134441f8c7289a3205c64044c58a16131441f8c70898b205c63f44c3898614140588b8509f9130e1c68bb0883f107c28184fb09e62e0a20fc38d175d0fe6268860307f2131420f84c3103518a631489a8924b2284310866d0c2d12764d884a9093904fe1848181029a04fa2c9c9170b251e26000878892430c14054808900dd187e184861e923f0c1403a831500dd2406184817f029e04fa235c00508d518b64d88953113e24fa1a7c2af05aa0d3c31648e786be283c1b0468b86c627841ae4689909e28ec42b449593521a2c5198688891f26c424a8a05091d029e18580a68917122c4d84719892a26c2353c6a713551a8e35189aa8d0f1a1c4d446858d0a26a2352c6a513551a8635089aa800f001c38c471f80021c7a463c8c7135d0d2e1a5898e89d30d3427440e581ca26922ecc5d91349175e2eb89a48bb7176c4d245978616165a13dc00104f51556001855487a30c2409f433986720f4231fc3310c7d2386182806e81d303a44d240e181c22692071c0e31349039e07389a491bf0c0c01741bd837a269a159c005056506e60dc89a680c3))) (q (ReplayFast.packedGroup 6 0x2d56373868296a719cc5a8c979128d2d3e14e868a8e8b1da438f87410e8a1a2a506c35f141a0d724eec34713ba0d024f0c08f06bd01ee03d89e0969311045a44b4d91d6000c1794b4b8ce625dc4a34b49807e06825a3c14f08251d1e3a3871e913f227c59e4b43934e06f44eb81be968316a459fc869109d2cf63af89f09677245c4824b39921e2b3259bc86b10c20cfa59ac25d0891170e4d285290b852cce4488975128d2cb60478112822b045402e81108c5318a44d74b2b8b6e1652331cb2b088e1d4c17945af9a0220e225ac4ab096a2362158c72f121e1e8452a82b105fd15f62d7857c83c3198c0f089aa9657047c04281169653038403280e2964f26c40ef852c964b023c1ac473b8bea1cea591c953135d025e0d0809703452c863ac8b1f90d2214258ec123024a26ea4edc3110532276a548c13b05e502963b680a4923f023448f4a7995ae13c2052c8810b662132050c0a5014215ba53ac9a7029207140de452b86620bfa288c511152229d46838d151a0229e21f5c52b1796269c5db8aa707d62f4c5f34a738a2229ca4ccca911331142e53a8a910a15180e28886028ca72a4432949438a56250a403ca93100d13f654984fc8a072a4c281497b952625ea261c52b09850fe629583ea81670fe429580b2816314ac05844fb8a562a4c1fc84fa898b0fe42958a9309891fce29583f90fe513e629583f909f114261fc852b1526142468846a987f214ac35445138a560fe4289450187f214ac2808c4a871b14ac1fc838c89e314ac1fc84f083b314ac1fc81d8888714ac1fc8443184d25660058958927b144449e43498a220d224a0c5111281206e288881a8ffb14443fe499d94ea26724cdca7513351436548850c8a1f2a446ab850e962f29d46c14b1594ea36122d0c5a10b4a0bc2439c87311b52c4e177847d16230a641ac417f82fe060c1774b0f82a607ea586c83b180a303a365c907121a26f2363c6cb0d8e0bfa585c9a90cb62c2635883c0960f08f40bd81a081cf039c4e780e4960b114c0a78448860f33e41838cfa96070af416182ee960326c433989791185287e50f84b10ce626aa2fecb5b0bfa2d6220fcd190d1a107a57fc9ab0962054c0fa4afd830a093c11a4afb9b6236cc38e8d991b392be66d488eb1b552bde43d885895eb269c1278af382a606fa578c6610cd226ac0f08aef849e08da576c60f127e18d45734aeb8eae1d7417846638cc626a253dc91714f52ba635885770d452aae3ad88fe88c7115c23187631297243c481400b8a56252c0058aa71791002e261800a94eb35f41ef8d7e8a572df44d7862916fd144653a89a687f30fe455589a50a561442548cd5b1ab22a4443a89a495cf383c275457b8b5e15ec2724ae5815a095454a4ae3936225dc451855288a305ec228843a91db0a6c228841291d723b447582fe88bf117c22988fc95c30e9c1d789ba95bf06140c388fa95bb0ecc1cc4a71815a29c244ec89d135d2b6e22f845312052b6614983690d152b5e5ad812716b12b561d08398809f013c5674ad3912e251a568c33d06760392567c03311bd2b364d782ff13ee1cac16a87a0959726c44bc84f487d30fa42b68344959325e42598362947f26942fb8527147e28c651885da94b326ac2bb8a5892131fc448487a0947f28fc4d24047958628c44f940318062011c46f4ac7935e26a40d881b30c4a27dc152877a958b114c21d4a9f935e2a7c4878a551561172e4d286f70a52172a4f9c9a90d5e27ca561c9a90d5e18943bd48dd8e92237248ec91d135d2b064d381530fa21f4c02a845f08912afe37a86fb0ba10ab63cd82ad0f312af64d38051134e11740a9818308912aee37e816f04610a1e34182870d0d2ae614b827a956f243c4d74ab5806e237a53ec54f14fa0bfa559c41308360a4c04e82f294f3344c6918d3114f12ac62a782ff0e561e82557c4ab092d29fe1278a7e8d7730c435d8c32883f34741d6cd2d1a7d07661d681d9083d2ab603c89c29557144402083f8955336a44768daa954f2f740e68bde86ef34e41bb8d3a954b023c0884aa3980e303a35ecc310d7a30ca550c91711f52a7e4d788970e5e243c4fe4a9d8532104a54dc45f134d0b3616682c705dd2a660ed81dd05dd2a5e124823094a722e434147cd8f9a294c3e74a95847a05bc1184a93992a186464b4a919ab20ec46ad4a79932e157c4cc8d511336143453c4a858d5a2a12547c72f07992a3630b82f095170a6420b429f853e1dea544c45b08412a1e22689ba950b1acc4de4a839a62350a540c25514ff061411645e184a2178253ec72b0f3929ee27688fa94f3267c6c28a731b2229de6d08db086ff0dfc1794a759b9e117c6e84a73927a1ff4307893f09ee18d42834a71847a1c5a537c7410e46226438f4a618d620bfa52fc6b10b2d297616682c70991293e3cd8a4f0f39296635886a494af153c17f872b079928ce4d285270f3628cc1318a310bbd27f6393829f119908ce11689fd0465147e28f83ce94ab243c521c72f04a71e6412987a0947f149c2fb85de947b26bc487888f145128ee294891b0f3115f62be84e4946f26ac2588153111928ce13182530bb528be341826f0ef528ae4d285f50ace152a514c9af13d227da507c557141d07be4f589aa83db07b40f78448944f023c1ac40b9891612b44d540b5816a02e41774a258c82) (q (ReplayFast.packedGroup 6 0x2c6a5ebcc11184a2f5a33bc4ad0ced2f260478bc8986b2c1467847618ec21d9c1784c33935e243c46645fd8cca199c17844f189e207642fe8b44968f271414d8b469863271448046178c96185a5fcc9a502422fe2592c4b1164930be1b6808511cd30b606285aa984f134461d8c4e8a5733e42958cfa8aab155417f4c2386220bba04dc09b05e530861898a4c9433194c6c6435b86b228641ad4c1f80d60bca5dac41f0ca50ce60958338949b15c456c835f010a0bca19fc889149901a619f8069068d13465da84d0900f2ed440344f3976a13ca4b7cbb512dd11965da846489f72ed427d44c5976a1312284cbb50a11305e1de830f011e239c223857096ff167c5bf4c0d85e615c414283449817167c4348858981312c4043835c8d8f302436386af03f9302617f86c70d6207f2145c311051609ea601c35f06ba0f2414e87d291bf093c11640c38186013446f4aad868e0d0c1428aac97f7126424d8b9a977b21a43858bbd109d13a624d84e897f3269401c80e896a3202c5a84bf786c6018c1ac4bf1895212cc46c4bef873a0c3c1cc4bed861e0c5c25e4575936220042ba4beb9362202c4614b07807e2c1a5f2c59d0dd21b8a5f1c89b17212a8e61f883b110e2a8a5f0c89b10612f6e4a989a897b310b421782f28fdb33e43f68cfa97af30f460287ea969b10bc5a64bd590c21d6442b4b4d885a2d325e8c09508392f3e5ae88ba979b09143414bc984a207ca5e3c15316c12f1654d892717592f0e0c38696978319b433782f0977f2b4c4d74bbd8b4e10ca5ddc5b5081d2ee64d3824f030a16220ebc9b1112e075a5dacc5d048a316a058c0b117962f4a5d9cd0f062e34325d8c5a514292a364c88a8c96af168c233426584ca09dc178410581fe04141a24517827604d41a2412990c221ac5ab8129067d02d64d282ef016a145a5d7c28d04f52eb62558584809f05f40274bab934a0eac01f80de861b02a418645b1935e231c52888ca8b5b16b42d882f09737072c0e389ba948b240c52288f8972b137c0c2823896e70ef42234b15976e1ed45f38be9154e2f2433c4aef817608f434cc699046125f608d8b72801325f40044a9392ee19844a98ad2949b0a1c17f4a27881e1c14504c59d0dc520de69f8d41106e34a44974a078e4628ea4fac3d507ae1bf24f6cdad1035075e400896683a307440eb8570845f08bc4f6823492cf25442ad434b92ae0d2a4b1c96712c630c46198c29183a281c60d49eb935e254c39348d7862e0c3c45d48d590c2200442c48498eee23ea3a5c9a912a628ba136c5db04da17622adc9b109de29342ad4731830a2bba35bc9ab13d6155c2a786b70c5e1a9c46b88d50b8d11b651489af13d21d2c5208961119211b439882ff14120d1a23ec47d077a1d4c424499d895a289a4cdc9f5135126664cc899c8a1f143c4ce44fd8a1e266a268c4d109f9130e2618bea816302c45f6499d962a2672282cb151b25140e2818a930a0a338a5c9c50319bd2c162818cdc8a1b354c28646fd81922e52122c9a90dfa09144d2466b8cd6191c37389ca836306c45c94a1782d6285a574c86f17352aee57489aa809f02ac0274ab783022c12023c047135129be3748aba85070a041418ab70f41286e3b08a6e928b137450d40b98cd226c4335865b0171203e4078944975319a44d449b5858a26d2567c88f135d20ce2558832861b00341864a11809a2b3a15ac3db05691dce15f83d513b515f6406857c8a571f8c3b987ed0a55227e409889e885736a46d58425085504e61eb8a108203040409c84148f6b250c3da49399272269232fc7251031158e32f85628eeb1ddc3ba82f0974f25d42ad4ba58e5e243c3cc4ba392aa13d25d0c97909e92e7e1ea83d705dd2e7633484ee973715b45cb4b998a4e1e7a5cbc72f12c220623f0c6f70fc122be6a8850c8b0726c4457858297272e4c4d7405180a2237a565c9b10ff625543308aca972b032c1774b9393d218944634b918c42185a5c7c9b109ba12424afc95f11b52e363308b508d0326a434086828ac7158c18f4b8b809a1aaa5c4c3bf07312e1e4d280bb01cd275e05e80c105dd046608b89d702312e164cc899a959f02ac0b88ace9707223c49389de962f34fc329cb171a9e194a328c0530ca12bee5ad812d16b12b9e4d78d891b1a368c4d6893d0c1e2b9c31a893f15f61ff24adc95b11b52e063b6857e942f1d34392871e926733e450b8cfa8a1724cc285444f9376113c0e5856e8e1f1d943874b7f9102219442c454d8e9215324eac1a913aa069a523c4e505e21dd442641798b46158432f831e82ef05dc0bc82ee81cf039c4d24681948e1a0209bc13705e52df64d58c1b110e309461d4b3f8192264a53cc9a5166229e251ccdb10ff91f2e3e589a68b5716ac59f457f90ae28e4426441b8826042c20d44e590122034178431f901a15fc27242b5863e0a0415a8ab896f703e40744b79824604941f9852e9077310441d8c1b18492dde06088de816f0bbc05b88de8d7b14841e746bb8d761af417f442b885626ea5bac80116e721944274b71817a2daa5b7c22b188d2db611e81a296d7022c47040a9815202ac1774b699aa236842868b67962a36425b2c29b0d152d8e375891911b5282e505834296c3114c2094b5f88a6106a5aec5b70b6a0bc24f3c11113ce044a508c18114212d5e43588610685) (ReplayFast.packedGroup 6 0x13de30784f69317319c4c54bfd98ce348a5f4cc671a41130e2618bfe816302c45ff44f398aa13ca59dcbe917f907460e889a4886310c44d2432d90d20cb258dc75918592ade5068c02939707844e547f9900231b2362c9270d891be63fc86f894f331ac4d245e1818e178250bca79135522560ef8b1a8cef19dc4d841b1836606c21f2c167142d0a961ef83e48157225459d402f815600ba131c2a51349092e1258262851709fc1454265956e269a09dc071027507de0fb8264998f00e409081c9009201825c0c86115ed0a263108b8084f70a2413d4c6585863192403c1e303ca2c0a280c501100d31960b88c6483f707cc02f81fa8feb30ec3fa4c7198e22f5a3cbc1df04a21e5a5c0c9af121e1cbc3934631935618c432e86a292bf168c2d382f0922721ec5c046fb90de244c37d46cf8d9e1f9a37dc6fb12bd3316430876310ad32a65b38d8d1b4236746d88dad0ffa18d21d6c3ad0a19273e5fc8570834f32a447c41a5834e273c0d243eb87d62ff258acb1517f9227644e854e9953243c325864d0ec232a2661c9c30d8531c66388c3a8aab1cec2aa403b80760d8a660c9130df621ca65fcb03156932f6149868a99770a4c1794cb989e22b94597412f96b604bc5ac4c9d8ec6229644b894a8c6b0d24301860f114a13fc31a84ea86570f1419543b3876626ea55fc169193904ce12a823882632d6409881328abb26a42ae8abf0d0d31c64438c1c902320444034b6b80ea2daa103c20718e132de12e8110996b010c0704cb38eda23e2658c5051b41130602a84c090231fac4084caf818e168c2d38bcc9677197459d4bf399f233ec3f68bf298ef31dc2ec4c9f89e229c45974c69976e269c5e58aa7193d16be63485ae995b33b46514c5387be314a655ca9b112e1d6c4a54ca98e9a240a653c8610ec6213a288cce510721442652c30f01da0d8a124c249046d314e4a589ae86530ef41944bf798a613ca5f3c8b31b552c466d48bd91b550ca625483fd0656271209bc4a905de0ca4588403b97ee00ec09b496797ce2ff247cc8fd14ce23e21acc9b1112e259a195c32b06b1328e6808c6896db00fc5b644bb84ba12ea650c86116ba12f264fc6790d9d32762d1897c85f70bec159435981160d62394c86f0e51326e3ad8c86911b05344464c998c5e239431286af0c7d325e4608b6a992b1b3c60847eb8d9e1faa649c30f0ee315c43b84c91914a18d2288cced0a21313e5b38de519211dc61b1835f051e1dc2268cc4f09a12a461b18bf7152132466d08db10ffa2bb2099c1331375323e04788aa991b02044704c8b911e252a37ec6fd0471144e2898806817f02fc045811094ef267c5b38a7714e51ca62a787289913149c3cd4c87911e249c4a54c5f9b52317c6d54c85912e277a641cd1f1a5a1a3469f4c818b6622044964b3b8c622e42573c085023126d602680ab136916b62d682f10a760f3a362c8a30c8e2cea2a0c6c50ab914ce2a08532806b2b9c177402f806a00ba63fc08f13cd24b6430876310b120fe41f892c98fb1d8c4824bc9979226aa63dc3250746284a59dc75b167531e60628a808a5b0c9429646818c4e1a025e6c9a905e2269c32e8621179a1c5a2f0c5a90bc131de125854a93a326c425489d118eb132424546f98e4a1be24f6c99f16ce27b2639c86f0e5e1e62638c20b05e531be487875b12091b063fb86c0949f1c5442c49ed9b4236346d88d9d13da2bb2394ca4f0a4e1ca2636c76d16fd1316262892c865b22041964c6b8b4e148c2ec4c1992c2011a600c53b14292fce3f182fe976708ec123823096331fdc43d8854952f08ec54b4ae786521e2249fc93f0c69296e52d8ae68a232ecc52d851094e7296c539492d976624b24c5cbb31315195e5d9865681672c6405944c596322fcc26247f396322fcc3f944f996322fcc27c46a996321aa2289cb1917e6144a280cb1917e614021c6cb1917e60e320eccb1903b11b3e5f986ce88872fcc58c844292b32fcc4ac400b97e6002c6008c188c1f296c307463594b618d2634cbb31a252ffe5f98bfe97fb2fcc5fe4c6797663452631c40f12091b063b68c628abb1b042ae85d094c31abc5304c65806e030a631c8650b522bda284c5a90dc513ee5f98bb3163213ec49689330a112bb652d894115d9318654c81d498bf2f6418588ea978f12c45e34c5d9536114c47c4c5b910214d63b68850895f2fcc58c86a9154e1b3a251c4a3095e2e6a28fc5350a3d31663f587f58fea13425cec9b112a62e7262bc31710020d12628c90f112e23ea626c29906b904ee09d809f813e0bca625c7051893196c4f743d1805200b436143c3878610820d4c8971295026604e8099035105160a2814107a12e8e4d88801174524ce4998ce494b737dc2598df8907730ac41d443193521f543ed854f0ace07465fa82a4839f073c0e880ec854b152c5168544853f0a9414f420b8d6a082c4d542638862098c52d879e988b05d44d34bf58d06174c3434bf397e607845fa4b0d935630746148b0c9433367469f8a188edf2d9c6d047698ed21dbc1784c439022201a037c08d062a01ba3b2c5a710d21d9442849e5925e142a1b0c36113ca0d8a620c0bb02de08f45784c3984a203141194c37934a01e41d580e6963709440bd823d015a136c11c471f85e2139438f4a79895a2232278cb1909e229e258ccb19018e)))) (q (q (ReplayFast.packedGroup 6 0x269c0b982ef1aaa01340cc86c29273063c0c680e08833047c49c41058a2e041420c4dbd8a9e1d6c6448a569b7709fc5d74a2d945a1e7269bc1551ab607345a148898ace22225d8c767081e2ec2038c9a7030a115c12786ed037e012c69b406380e2018c0ff4db7837e00ac2244db58b66220406647f18fe223f26d6cd1f037327ec0dc4da786da0d0a5d0c07516e12c0609385f294d311045b6492b9362202c5d08a6916011f861a2807b0fc226a2490c07512410026382892b00112a863238aa09b4b20344894d9f9a66265c5c2899f127a13ac49f87fd1b3736c46d08b67115e365e3468d429b2b0c44140834497a30f241de885096c32f442094a1f84c203b23a1cb5d143e227c14e874316c1287e2db85950b6a264450f4d9392a626a26c8c5b50b6e264450f4d8b934a0394082852e8e8f1c8c3a34a3f934a21a451f4d87936219844bb8552822f04941db81169b0b16240df802b156509f613e8bae8887110c2684d83879221ec1af40a981520bbc02680ee9b03269c17989c301262d0a6bfc9a702e6114c56c87bf1afb269c4e182f302922d0a6bdc15304ba07fa6bcc0550f91359e0338d669aef26940e289c30a5e35d603c80e69ae7271c5564d2b918a34aa6b7c1c51add35c60db89eb0c421652549c595152535be0a381be928f254c4c8894698e307140e489c3052631c2186c08b06192dae0548a1116d60bba599c95310162cca6b6ca2f053e0bfa319c90f0c6529ae2c887f194d623ea3f7c9b109522714247444b8fe21fbc2254d6b848a08f42ec406d934a0eac594405d80da01741af405185de0aec0bf80509a6b269c0b78d349417282c1a04d6780e2282c6b34d1b9286269c5e58bd31a3530ae6078b0d18562a8a58fc763163d35a600e8019010a15c41af468193521bdc340454b934a15b4432854a8e9321ec3b687490f91359e03880670681359618882990d15358e1b68085023e029a2d6c7370b59028e02a80a29ac30214473806d022531c65488416888713c44a18bd312ce30442218c711351357e14c83d5178d35766d88aed8ffa2bb26adc529123619625c4c3a1171135664d381bf0836270a6abc91111f515a64378568996f1f6c5cc47e38fc613ca573c11f15cd140660e85008113022465b45119a5214426aac2ef1326030a6a9cb4515ae1aa26a8cccf107d314e1e98c529a9f1d0c4f84d4d936216542774b6187a62d822f5c0910bd604424dfc30f137d35260e4804b0dd9256e4d489530d09218e431895a88a311042284d478ec20f941784c6d903631b46d747f1950a1fc42254b818eb22e02298c9ab02a614c2618c7f718611afe3ad86be8147028c2244d1f84b6347a6a0c5b3189534f613084209a6f051c1794d35973606fa697c1731386070a695c04f05dd028e05181bc941326c433485748ddf1bbc5044ba1936219cc5d04b5f82a62d7a693c18509be10ea692c9af1222225c3934d2384ba16222b1c5b50ac5348643e85b31175318e0c48c629a3f05542244d1b954e259a525c14903851a8635086a3149626aa51dc70f14752e0e3b68b82894f129c4dd48ed895223b21e1c4a70785345e4d584ab02a607ca587c9ab09562c3a67cc4410a352afe2548abe995334a4641855f0ca614346544c6383020bba3eec053077e1f7417c4bd78eb62616487888f18c51f9e6028c0f0fce26a23f6c5b318b51f8e6348bd68d7733944c4898519f233ec3f68cf10fc62c1435d8c3b987613ca68ac3c910a133265828cc89a27243c3ad89029a231ffc4018d0f881e32ca686c03f0746038a685c5270bb5342602182389a0734144c548a58eb62292680cc43110e26a267fc9a90fe6221c6214a9581762a5267ec72f0f3133de0f480bd046520fe6728839107d33d61608c7a96fb0014530461190de148c3084ab9981e2df2394c75b0e510b1e1638ab899df0a4c15944ff962236c2275c4ff09d533ae374850899d3132409945518aa22d2a5cac2d1072a13245ca4ce783c219a42454ce38c421dea098c13116b53386279850299bf1ba41e04821853a20841b14cdd83c2011a366c5b30d99335e69f850c826702b40994b89815e2e22577c17b15dd33565c98cf0924307944904883848613a201ac735006900264418008946b28d431d4b5996b618245ac45698ad220d440c4cd3895a2782668c6210e4d223625681e311191f9e3f38c708a0f01ec06f44f789ee141a511cb7d09a1102e20583ff09151236511848c856f0adc5c446f991321be2099c23d02de04ca666c1d90cf1332667886719a0a2fa2315c3251991180e04488e08693363c6ce8db30ffa0d2427b86030a0d186e53086848c2f226c338861b0c56185a665c65b17c93326254848a9923363c6ce8db30ffa0d2427f84eb0c0732443018daf18db362449b4817999e205a635c31301da0d7a633ccbb0d1531564488b4a986321ec5ea4c2d9a66350a460c08f023122ae46088aa902f205c41c8ca28c6b36b431a4a1d93563194177853d83ca14f24bfc97f143914f64d5825d0a79286650c8dac980736a45a68daa980325e45694bff856a14641774a5b8a0a296a5a3c6250c7d2ae61978ab8955b0eac5564abf8026003c5a3496f83ce004c618430d80260054186475d82c62afa2cdc75d0b363002281c96f0a051196232850292f725bc4bd460f88ca25ea27fc60f09fd) (q (ReplayFast.packedGroup 6 0xcee349845304aa12a425a85a9134a04cc4d4817b17f6095436f86e10aa2000407b833b16b91546264804d0add12d61e388a6867705545f1424393620c4c2548719134a08f45fc8255142233a44e887cb05160cec34742418882150c33a415780f60f02030ca510f3d00e64d784b5029626ac36f86d30dc216d42db8039132226a44a989471722188434e40398b6e16546c8874302a626ac0a4845307a62d742db85950b6a264444f8d93053a16cc2d489a50b6e16d4063855116a610741898ad9169e14bc2b889c7139e012401c8061048609040778157143d1a7634a877a896b12d44d745e181ee35940a489ce896b16d42db8991173a26a20a5c6930dbe1b4c370824f0bc2077c0ed81dd0b5226942d985b70b6a26a44d889af1322254c5ce8553058e12d4595831715b22e44310808f1abe1a743bd80a9029614ba2f0c9af0bc21b7c37089a90b6a26c42db899112a62e742a98b2b17221a7451b45e1818e05ec26d89b90bc226924b7c9a90ace2c2a28dc8c50a35256e3ed8556929f0f4c26d82d105a6132419046938dc216d42db869300fe26ba2dcc2550626136c1de85b915a9233e4678d989273218467e43e3988a2a6c1f148b5934e05c412e804d116924864d7862712220aba34bc17f0d2d234644482fe918734746998997170a267c6cd8a7291271024224402992ea00a452488c29107194c43fc68d1a7d191632288b08ed726c444b87928df31dac37c448d936212342484847936e2efa34fc15502a61a7a02ec4ad011e09743a9811300ba0bca053c12d014d1f5e2d4887f16411f3e18d8b888d1f26942978d7505e5135626a868e8e8f269c2298af28d4f28b43d0468f87761082253c4a1094d00c601882ee8ceb05cc562462b803a006418b85711419181e1de8bee8987130c5ee80b107f22edc4ff8bde897f269402084be8bd735c44d745b985a62e522d6c673144d161620785ac8a0f19d4347444398c635521c6c38d0885124e4058c0088fb058c5d844139a46269a1f1cd49134d0ece4498d4e872b224c3a3438f8fee2e021c5cd0d13490dde15c8cf886630ebc44143218c5626c2167c70519950b2e4d8849309150b1e4d888d914ca13ba0eac3211241068603c8d62831f26ac51a86a68303096c2f5404f859e013a0a8c94f198102261ed82c6801f003c4b7406b86ee34e2033c3b3194900a65d389b0804f269c0b78af4804b009c01489a707160e4c1c783950ef2009404488c1191e023c12e8151187212c44d78c51193a225c6438c451536054c2988d7b168619cc0358d8115661d4c033897917d5054601289a7072a0e2c0478c8f004e00a41c9838f0ef226c425689af091630e4033c3df121e269c12e8d1311f62a6c325864d188a1f2c4e283dd1af60c144708067081e11f42728a1a827f16cc5018a3f147903ee06e81a0804b269c0b784b1004e00a44d3838b07260e3c1ca877911be04fc012818f072a269c01480270726237c0a8877901f616544408181134e0e4c01381d4831f26c42458491138a0f7c4d7890f11f6192c326808d1102238448f8335134a239c2728c0a8303302c4d240fb8c9631444d740f781ee03ec20941518ef2193462889ae827f0e4c0138029071e1de409f8181134e054c0a8824f089106064d381530962122c6298a9b049e112209fc9b1134e054c0a8824f0891009e014813f004e00944d38153049e077c2248151136104fe1c9838f153203ec5938a990052269c07b80fb027e32744d74151995626ba0a6c11b190104fe54d892709621612014c9a707260e5416882d3027e0b4c1688393071e00a44d883d3139104fe54c8a7e81e7188418e408984ba2dca014c02905a60b4454c407f924e31ba014c9af0ef20e544d3802903020534184838501122d7403f880b10f6216443489a90cd22ccc25883d90272114c079824f1ab103ce4d280791272039c0df80f30dd901fe4d48779071e0e2c1658029070a05441eb89a7027e063c423807e831f269c0a68181031e254c4d38181029a2e741f18a1716960cc20c7c3df11220cc203fc953134e06040a6862900fe0cc444885b111c6063c44889530cd20a74468899d0aa5063e493862912a619a43e985c70fb601543638d6d0382256c12286e9031e141a198c9a70962114c6ac808700c60d7a0a8c24f134d04664938bd68113054444f402985960e2c1c2838f072a1de44c9891f011a23844d3807b0c0e269c04688e100f605cc4d285a910d20464044802900aa09741828ba913521ba453c87d710f621fc42383310b720e5c4d745b985e216e43e78a9b1ade305a3ebc9a510d229e442c8595072e26ba303c08d060a220448f8ba9134a26a44348c0b0dd2204c1278a7905e2181c38285308c0f26a43258be48b730a743a08b24866326943ed87d90faa1f5c04789a90cd216e403d85670ada153c198857106be334c1a184b3136e13d22dcc9a9134a098c0e886070b710a7e4d489af0c4a2f044c8829f0b612dce0478b729b93225c5ce4dc7935e22444a98a288eab12cc3aa4aef86621c0a04dc1bf1b6e026a37fc6ff11b51d2e4d489af159a18843a5437f89be2bba1bbcd3b06ee0dfa6e2c66912a623626e1c9a912a6011a444c88913511a3e4d48953124a1884347877a9b83269c12a87be942b01543e8461d877e014c08a45a58b4a2854291861c9b7f) (ReplayFast.packedGroup 6 0x269c63481d909e232e45a28b3104321ba402686c304a6220416e4253935226bc487886911921e84129879905aa29842e783c093972f4c4b342dd94220c0c2ce84710906319416e89cb0afe192c6a782851385353e08d8b8097ab046c5ea4d49943e13ca464c8c9135d229e4d48c050fce077c4534d2783b213c45a2859f1661348e3838a849a2f36dc55981be995334a468c8d1d1a66365c27e841f0a1a2d9c4d08ca881cb269458080e49a1b07642788cfd968a18e45984abf8eb21b3225ccb5d09711ce622e8abe8e430ad4177471f8e721c8438f4b1990ca2c6266ec86d17b1052e4d882cb0296337261fcc29187d337e4d884a90626123a62ec74d1aad298e5ec8853101a1dd22cdc0c70b36298c58f4c598ec62f6230dc9a90e5622e430d4c3999ca20e46564b9d9362077c4a64673935e088c1ef80c1017a27144d889a7146e1db433980fd18ba19343258d4d12a626a207ec9af018202f44e283df008a086c113894907921f2c6e080fd062e2e744d440fd8ae2293447380fd07f510066e08d7c87f70fec20084488bfb058c4d486e90bfa15843128682986f1c04371474f808e25bc17f403d839200f43a74ba7986e26924a4c949134e088c51b4949974e269c05689a518720f7c4d780c70ce6031406080bd173e1db43898851109a217c18b8813081e317447d8cdf18b21c04383894917e1337e67589a8974f30e44d883dd07b6275a449c9a90cd2337a39dc73b174d0ffe1ff88928c57021c3154cf985e60a14159435b81fa040c1ad4777819a21943bb811b10a5332e4d584ad179133064d584ad1791324e3b18c8a8bf324442fc49858ec6261263ec90f18f930e661c89a68c7b18f44d84c8f936212a41654c87896612b446c4c81828e07144ec4c39818a30e2631c9ab010e07cc4d484b3095a371261cc9a9044608ac4d780c70eda213461c889712a619a45f887131026103c62e831718b3086c11387cb008a3704526857102063594224875113ad30e64d884a9059514b629689b0986f371c2fa8ba692b714e44ad451f8a3e28f2619c04b0392070a02fc9ab02a636dc5878d1700be25e260bc03d0392068a605c15300aa23342c488f8805300a44d84ba78dd22e9a600c2d50d4d290652089a6808b031405689a5122608ac022880b044626c425482ca97d7191c2844be58dd225ba5efc179081e33aa5eec9a717b7014c5dfc9a7029e290622e8448929b26c425582ca926b26a4334877a84f709fc13d470f85e21c3c49a437b9a720dec69d48db88c21082378c90d0de221b44a688da808b01144d4494992921b2a022c045134d233602a8a9b089101160228bbf0cca139405680c512262692464c8cd14822322022c21b04462efc32d866913620c0c0224bd990a2298c4274bd78c4e1962539c86914e52efe4d786d307ba0f6c4eb4bb189ca244a055c64b01551b4e36989b0808b27140228d1687730b3c4d541fd8772324a04dc09b03f91bbe32386ee975315c45054ba78ace098a3f8c9170fe12d062ca8b408b57059c361805508f9166e3b185aa813b19342cd4095813a02544ec4b958ac215f22eac7590ba92e462918ba496f31db46da4a5b8eee0f3a214c8af0ca6143c52d442396f2108c2148b1c952b096c3828a9497132fc45264b39967226ba5c0c0791b4d2dce528879a96a71d8c6284b4b9ae6068a595c953135d2c966d089a11ab92bce27889b5165d2ae63e482d90fa129e64d3815308a6357c0438c631b09104e2588b128313269c0c4804d082529ce387885094cb2f646194a53862615c41b24a358236328231ec4a90c7905f60be82c5156928b64d88891173919160b1870f0c891fc63b187f093b3269c0df89d903811fc632387f0944f204c40a859509da212250fc1df142f26a46028ab893ff0bc43a0871e8a93078433485488da7225c36949cf934a047c61b49c98e06000c035499d85260da41ae497981360524179494f91021d6460546d98db226c24a3c8b714a524d62728394923300e44d348a79356306c4438c58913f12a41898ad88e870c4c27746df93520f042a0895d123221ca36cc9910da7254c163469d87421a3a03ec07300fa238234ac9a90e9a31bc1e08693924624a4542433b809203ba133cce905a62842121c2c11a4d052e4db89350e3103ce4d884c9091900e64d780f3007103de17f8005138503ce133814b13561b7c36986e10b6e03cc4c88b2b048603cc595880b0b52269419d8255062e1b7c3698935135218846bf80f70ef5090e4d489530c4224943c986950ef503de10581a081e7031c2d489a5047a2fe407b81330b660cec12a831702961a4c22986df0db205ec4d883d303ce07a44d4824301e605540a489cf0d3a2b6441388290d3d1a76179852f0342082c054818f1ac903ce229841b01e515464a789b0867712a44d884b304ce052c4d585b713221e4c4d440f784ce1a4c36f80c70dc2085426d821d044a26c42d985b70b52202c5958317132226945d080f717b62fc207bc309134a114c56c80f7061203cc0aa8925135103de5b583d5053235945b089ce81e7114c07b82ef0152013408f8d2e807326bc01c84db136216d42db8991173a26a201cc9af08a61b7c36980c702f600e44d883d30b6616a44d28255026626a40f381e9062612a438c8243067604941d380a901ce000403d80f316b9))) (q (q (ReplayFast.packedGroup 6 0x2d1456b84ae81b3036444b89ae81b313cc19180d90c8e12141bf832301b2191c324864319e2311c5e584c30d122cc42788d1b185230542328bf7180a30aa242cc471796130c5ed846517ee30fc6028c1281b32f2c26180d9188e1a6c06c84850be11a6e5ed846517ee30fc6028c128be3311c5e584c3184211946028bf7182630ac6868d1a890b0dfc27940d989e60c8c2f88d1b1796130c60a8c290d8a1bbc27983230be2346c24289170ec6241454d80d90dce19a45e589a70f2e35045a28ad7095e2cc45f5869b165623623cbc9a7049e13cc19189170ec624144da8927011e357c54c85308d8b30fc50b8ce081b3269c0c28bcb0986346c60a8c2909b61e5c12781df01b2350436284e881b32f2c4d38b4515ae02b446984af166216a458f80d9079223023cbcc3f142e3382377c4f30176137c16086068be319a40ec84f1168a2cc42ce80ad0dde17c458f84df0582181a242cbcb098630a460887e719c10c8e2798bcb0986269c1f58c291a020c8c5e584c307d6305461484851a02193432583eb0fce31a40ec84f1168a1e5c598448599c2301461543238fc6253c6708b0d007207642788af3168a2cc437484850be22c7c1d182c109be0c8c6304b0d98d21f9a4a7c3eb1796130c5868c11190231a23cbc595129d13ce5e584c30f2e2cc42788d1b185213cc5a08cb9112e26ba65cc647193d13ce6348c110a061f9c2794b419796130c3cb8b3109e2346c60a8c29188e11945fb8c0518551e5e3cb8b53135d1f8e5e584c307d6305461489ab183630fc64087e30a051e5e5e584c319720fac60a8c291a4e32e44d381751a02192c3268b410b2a08f43cb8dc9135d349e61f8503142e13ca5a0c763168134065e584c307d630546148c4708ca2fdc6028c2a997332e43238cf10c92190c2ca894e8d131d8c43485950d1133c66238bcb09862d1461081d908ca346c5fb8c15180a30aa65cc76318a226ba3c4c9630f1132de5fb84648f131e242324c9f922e325e3b188fa961b3054586448582de08f40568af10909322e0ec8942990307642788b45059e2cc2191c3231425304660a8c11107531d61e98674987f26ac60d8887187d30a60058c1512c52a8e60a8c29154530de5a28ad7016530860058963180a304a5edcc1b1356002c4b28963110e301c6094bad85862eb2280c927191513e627c8500978b339467685ae975b0e8415e803f01692dce43485a917b127ae03e82f291b7269c12d81551b590f2e13083cb11b514066808500908b26bc48789ea825f2bec0978845037501862a7806107092cde026844888ab1e743cd8619166d108622a83c7084120de49888368977014c25d4b35978a269a4c3c9a7049e077c0c289868373269c22e8153006e097402981b8964b34a420f47c38f8626c2577cc75136121fe68c893110fd06c64d789531122371c17f8a51036120d632d86e5186d15ae2b586b1106a165a558c9b1086615d20f7c9ab0cb61c140f746fd8eb2204c1d94459818e16a41164051879611642104037934e014c22e80d4802b0bbc01b80508027005400984dd0df92a564a9848c95231c8c178408181020d72536c37d06f22e6a52cc2c109b210ea518c0150026325a50fc9a50ace170a010c0530c25006e0b98021003a006c2298d7c91db0f4c4764a11936228245368ba28bbf28c42ef4987934e26ac229805e92eb12cc4ba82ca93070efc062831b073125fe2b882f305260d8a364c9a90dee1b22471ca9b08a623e2301ca990c05229e43a839d18b51f3e0dc84488f870f4c4a647b396ce2c923d6c897135d0da60b7858e86c30c5c1b483608f1330ac5fb470b980a30aa36dc90f0e461b6a274c9ab07a6017a24eca851a4625fa188c8690e150a0e2b0840e844f11841e1421b9902269a07ec0ad134a26bc11189490456086c00b80fd08ba269a07ec7c30f661eb407e8311193a21a41418788802f005c00889b107b6127210dc2270436269c5ed89d6883b2a4420e410b95de01aa02fc9a710662eb4085805e888b08fc265844509d11e1e18982ef09922e82366c983130e24cc6784679859a1f3a2f9c4a91841173e6028c2a865f18641428633135d052e278867880d301a44d4409d8b0222142f9406980d2077c4d540698f0e28142788b2f1662229c0578069048a1ba438b89a680d3229c3c384f1165e07645a28069152a269a034c9a70f0e229c197875b193e01a40f081df03b22d142788b31013a33ac434864b0d9a0c4c2ca85cf095226bc487814b1b790cbe2788b2f07463194264832f057a2702453c78703b22d1469384f11662220458f4787962a31a445340db81b603ba3aac3331ac905de357878702ed173e4d488890eaa2962241c8810b6626942c08b0101d111ee2d4887b164111c62978423086f0a4c20b411d823e021408e43858a9e05de6448ab081ab269c0a98b3480d3120c23880d502ee0fac16a88a718d207645a284f116622cbc4d38a11086e1de40b8830307be314c4d78a9b121e23ec32588690b3a220429a814d129e0e142728069113e100216ec9af0e56238c4644253996e1f6c2938b7282ef0f6c26440d581aa05dc2648253162a31a445342d5988e287c26842538ef213c45978a11134d05de06a84c904a605dc1f588a684a72cbc2788b1518d2229a0bbc00d01aa186423d83df03c2077c0bb89a91356) (ReplayFast.packedGroup 6 0xe6408880250771055e0408b710102096c02a89af02ae07c432581750b521ba436189c7068218641e085610e9a1a6a0abc16f135e16a412d86e900aa2fa436182e1068207240e283db050a0bcc0ab89b711252dc636989ae94b3114c1e98a59122517ee43485a904b6015403d858b0bc6033c06b85e501dd020636b8080882316542b543fb9ac20f1c1db8b9a810316a412d805517d20d04591805504b605bc36185a917d20d043748281050a26bc4e182e107be0fec339841104ca114c0be87cf05de1014040441182ae26dc44989b10d1210442fd4b2390d2186431989ae920f17cc3b68bd082af055c1a142e180aa096c0b786c30b522fa41a08285138626bc1408b3b120e26bc59d805504b605bc361828513860a0437482650882275c0be82ef00e62dc43bd86c9044a083c3148b2d05c2067a483c8931362225c34484110bf71bc444b85a904b6015447c871f11f623344d589070ea21c1438085fb13ae045442f8bd09127015412d816f0d8607140e486e907821dec03d85610c5218845d4800f0eea275c38f89ab0e0a0454396c3c7076e2fea32cc17d191a0bba2fcc25b0bf2189c4888a9b0cb21cb42b744118dd2104444986210ac21dd2208cb231269103620684110f9d2fae5fd8ba897d3269c0b789c70d850d06374834107d226dc3434be581fa311a42bc86b0742215a5efc7ff17992f6e434890f1b7925464d3875b11f205d436147578eae203a402c80b137d197e40289510cbd0ade18d839d056d27264e48d8c8f6734c44c78d43170a22bc3d94baf894a127c4dd49dd877a31fa41bc41f0851143649888371a8a143427e87b286830d1c4ee8341134a01ec43a86e90bb11d4e2b8830f06c91d264938748826b0f2443d808f0ea503fe09a80ff1296324c1ef84a9082d2e862d983a110d6316a5c9c64b11f503ae11e80ea96c7128424c848e96ab30fc6038c2a96832f944d44b3b936e254c66f4b3789ba2baa021c04313252cb60c28ac48e771cec4d249bf90d212ba446c1f90f39062e44689be828f26bc0c581670b2a051a41bc83710fd2c5668e8d1910c12c360a78315862a308a54ac45d1545278e4db8a9491b7278c4d8431985de0c645d7480f8e46203a351c6a511b61a8a474cda911d236aa582c44114b12bde6948c828fe3340c49987f095e736646cf48d38ce2234c499c93319d9111e04784468f6f200418b863c8057269c0c28af500562ee23d8ca9b134e09740a980490f9d0cee3528d1f0d410486090833a8ab71edc3d887a084df156c27781e1146d09a6134826f0d4113c62788b3b1796052a575c0c504aa08b23e7c7cf134d130e60289a9184e130c4438c1d0fd5272632989c91a7d2a8e4d3805304aa020a550caa712cd27fe55387ea86eb09745964371938632f44e1837106ea2e6a12cc3130952114c12a818504b2079c0f489fe865712a414d832a94f301e406f499d89522672535c719135226dc3138b548c0726c426d8b9c83ff052c3f540638952269c0a9808f19a607fc3a980630c0528c61e4887b0be5285e39788610f4127fe4ff81bf839e06fc2b78149009215c24ffc9a71aca1a2c1778411166d27c643d880d1099262e4d4856d12c21a024c3caeb13e1260e29488690f3525e61e483bd117525662298d2e9287309461d491582a6170202cc059196907660ec8b3b179633323c4c9590f1124163b4879712c630fc65b44838e0a120a28fc7670a3d05de35881768167322c05948d39a0e2fa2460cd0717f91fc6683898a8fcf34145fe46cd97261b323dacb9319e5134658286cc898730f4268400b8986002a058c0b118251e5e0588c148ed302c400544f189e21ed23afc4f1128507660ec87b48e3f302c4d3470b8e3e0bc230dc8b70c351bfe32d8bde8ddf023453c460392f2269a006c00d0c051b1626e89828d371da44ff45fd930e26aa009c1e90025008601089a686c3202c1b0416b82d617f2315c80b0c551a266e289b0883310644d244b58b522c7a12cc259096919164ae8b6280ff223c03f45df82ca19122c8c315174115ae6e489b088fb15e42b54327864e28c200dc01b134d11162ef89a487530ea422243b3922a21b437f432382ce11f20a3c7570765017e0a3805f166213c44a180b1162a30a46348c110fce338202fc323134e03644d885b30d12312c3b18647122e093c0ef816f0b2626e426d859114d62a8454d83df00bd1a261918d4113550c8e0a38b3109e2250c0588d1b0d120c8c6084689828e2cc427889430162346c6148ce106461f9a2c9c881129113ce59083c91181051e06c89b1028e136c27985930b5221a42ea44f3968a22540ec89430162269c68d8bdb0266305438584f28be3139469043958ebe20241ca459381b226c42428146895f1d6457b414781b2269c0a38763136213745e584c3095e25144d844af9356306c5ed84af13562f2c2618bdb183626c426e8647154232041ef8d1b1546140c6a48320895f0fac0998aa309e5051e06c8bcb0986269c12a80ad0b5226c458f88690ec60f245ec884f062e051c2d48881163d051e5a281d91a3630a460a85f103be12b4460808f19a60484331814703fe301409d8c2b19c21f9c634864715421fc42c983df095d17c65e584c31a3630546148c3f142e3382279cd490a0512be54d8832890b136467a437f9122361a191cbcb134e)) (q (ReplayFast.packedGroup 6 0x36a07fc20d1a1503ee3d187ab10a1035e02a825b02de1b0a040c9b109520f4c38c40738c4a16c202dc08103a6016c4d88073135e09c45a9407380aa02040e9805b00e6035c4e381c5039226dc0b785a904b616244d589af032224ac2598d7f149a02141de80a681af05bc12d86c280e7016c4d8807301ae271c1a38619135e243c2b588970bd5035e0b7825b00aa1b0a032c9b111221a2202dc08103f2096c374805500ca035c4d7805b136e03ec3828889008e0bfc00289c301ba116c5fd40fb80b626dc37485a900e626bc0328a9b10d2096c02a89ab08a61d8c0d3894b0ac205ac4a383cd0dbe10c43eb870913b9016e37485a901ae26bc03289c7153621a404081f900b60d0c1a389c300f6001413f80ff01f629841e040ff8ec603fa07dc9ab095a1d6409a885109b200940c540d782de096c02a86c280b70db402d834280cb05bc039808103f216a412d86e900aa1f3c2b789af01ae1ba412d805502de15bc4d7808103f201944db80fb13860014088825b00aa05bc2c440d7822626dc06b89c3000a054c0884113921e1d8c4e3886906860d1c02d861913861a9c3d780fe822326ac02388d081f7019412d805502de035c2b740cf8936071c0e580dd17f6129c2678420814f360c59040658dd216a412d805502de15bc4d789c710d202040fc834300f6016c4e1800500ca096c02a858880cb26ac53083c080b701ec12d80551702016c03282630bca044c3ac8bd080e701cc07d8a9b0222029c07d81af038a072404081f904b61ba406789b7022a096c02a812b0e0a037422d8bfa825706bc12d89ab095a077c0fd411593863034002807b0d0e0cfc36381df135504464d889af0ad6204c40a8d0e81f7029c4fd808103a6015468f80fb136226bc2b58813102a1654207892481f7096c02a87cf014e07140e4808103f21ba406789b701ae270c606800500f60cfc0a989aa81af126c12d80550f9e071c0e5815313561c1406e8bfb094e0f1c6b480450229033e05389c704b601541a18347050a270c6b3805b00ca2bfc38280ef10b62522039c0cf050201cc06b40dd810a04ac1db811281af26c412d805504ca12a41e989d709b605f457740cf814e271c03989b1135e02040fc81d30dd201541a383e9136e126c24c831d0d0e188422089fb0392096c229858913561c1453080051afa0fec2728a5880e7096c02a80a713f626bc4a9808103a601cc0c88711096607140e485a9149a0f241de8b2080e7029c4d7895300aa136c4fd81c50392096c13284530b120f4c4d582410926227c6be85f300e60edc1e38bea814f096c02a816f0d85020637480cf0bf602044e38b2306890206040817504b6015436140818dd2033c2fd8869014e26c404080dd138e0d144d786190c8a2d4c07d805501ae2ee44d540fb8eb21e7a06ec16f04b6015436140d78e0e112a067c0a7136202042d4825b0dd20154105807b01ba07c407d8157136e1a0c13981110b2a033c06b84ef01de10cc2f389b281f703740ba825b00aa1b0a06ec20b00f6029c4d885a90dd205bc14189c702ae26dc19e86830c5226bc3f08397054e151406e80fb123a15ac44b88490b290a9e03d825b00aa0b82141c16f04b60154361420b814e26c40408b2b050607240e28c0d135e082c4d8825b112e154c34889ab010e2bfa141c25b00aa05bc36142718c9610420c8c9b10d1213d440a8990814f1ba405385fb0322271c59183448323015412d816f0d85029e36b80a6822301ec15385d90a8a217c10685e504e20d042e940fb807e03ea053c283135e271c4fd81c50392044404080a703220b7c1748cb304b61ba417688f10e3e26ac38286b300f616a402a87c11246252407780d70bb21514436860885d324743c242df80aa30341a28d9505be003c4eb8ab5010a13241a940a78506055c4d780810b521ba402a80a700f60c743138351041a17942e980051386016c032885b12921aaa053c28302ae26bc4e389fb039a07140e48111010216a412d86e9181a0d146ca820b0c32029c17483df112e226c5338bd709520d442b0874d0eea0c0c47c84c915de2334115875100fa0bba174c9c70416029c4d789b713f60a9c2d486e900aa17e41a8867f0e4e231c17486e9196616a417686cb10be06842ed435391c20bba1a8c31d0a8a18a401f823d033d0a0e12d805502de1b0a088c6e906a204444d7835302ae271c0e281c90b52096c3748055008a05f4141807b181a365426482650cb10a0e4db844104b60154141820d0bca2fd40778005025a270a1a8c5fb06a2271c591834486a705cc12d80550d85044637483530dae04421a9c5fb06a2271c5918344824f21a42d4825b00aa162c2f185e5024e02b4077435182e6096c02a86c286831304002853f138612dc032860a81bb03745a4405d838a0724396805c822304440ab89b7135e11042d4825b0dd201541a0807b05c20a0a1a0c11102ae126424d81c50392096c02a8c0d02e616241dc83fa85c308342f28bf5000a270c02d806510b625240774283863a15143148627160d029e04280a682af271c2d4825b0dd201541a18347155a01ec142854513861794096805b10b62524077411182e6096c02a86c28103020417086e902ae21a404085a904b601544d786330db61d8c30c8b7306820d441a983c105060442170c9b10b522012088c4dd008a) (ReplayFast.packedGroup 6 0xa0418c425f934a0eac01f83ff00aa097c22083d3019e19d212fc90f07fe26941d580550f0a05d41a8889f02e1033e10c820f00b2033a0b8c219044635dc361414d87d2243c43087630e5e24e43d081d302e2053444d814d0f5e192c63741718ec6243c49c81d30e5e21843d087af0f5605c444d889916ba0cfa0b8c763121e24e40e9872f10c2277c12f402f82e200ba1f4c3e9134a31ec1f489a518ca0af467443e9934a0fa44da844107a619d415f8ce888171bac486886287d3243c3b683e9113622645ae8ca1019a1f0468843e99a260fa45c987c117a910260e2852e880f1e8c3d788f887ff04cc4d2430d861a0c4c39c82b505762daa1fdcd33132e143207ec0fd13710fbe05689b88583114c1e982c087d307c442443cd8f721f1c48143b9924e26121c8c94913710e3e373891b17ad0e26447892706a231f219dc9ab0cb615e4358833a80ff01fc055816315250d3e17f834f13ed001e37287010d5a001a1c3c1f103d61b8a1c1c7590c8e0d4c0fc43478eb2203c1a388a109710d8e60284c486a716d44f8435190f607c432584e514362f3a1a3c65b12a62d42109c21311190d0e47589f686830f7c44b82ca85a72d741c742af8b620abc6b642c182e62c12138c2d313a5091e4d2803f14420f740b7823d0a32091a12fca430f32130429984be839f077c4d7890f02a6019c02a824f02de06bc192875b039e14b431e83df1205091e65f89c4835f015454d87ce828f26ac12781df02a612ac02a89af02de23340e782cb0f860f7c68940a3808e0e12033c26300aa0994033865b19d607c40c38313014612d41e48255113e30bc6614067935e26ac0ef815309561db418981470cd215243e1816f0dba019a0a3c9ab02a6098c02a8ceb049e061c0fd88cd0d862ee44e181af15b1028e272891280cf1c6c12788cc80bb017413883130952051c0f0865b0cd2339c246840b1356126c24c8407081201540b787cf0c46028c12f81cb00cd073e0a9824f177232ac224414786262b3c13186e900aa33ac0c3814704c633ac0c38271062612a402e8055075226bc0e78341080e0ffc3118219048e095c0e58b8f0932019a0a3c8690ec626bc48782c1039e0d0c4d5896f028e28a21a1c24f07fe2e720e7c26319d607c41328a931356054c0ef8cc0827b1654427405d862601740f086690c7a326c4d7405d827a1d8c434826306261ba402a8ceb00ba061c4d589af12de0b0451e814793c62cec10c83fe827b098c132827100aa26bc1a18271062612a402a815303be01743348549028e102c1f78407093612640b78a750f9e1bb412f81c9039e2e6c1b18c09027a33e21a1c9ab0cb633ac0f8818715260d0412a83fe868312a41898c8f04322fa4206868a85c32734007405d84c6077c132827106260154675824f03e2061c1ff86c3129a2abc2ca80a500b909c613889ab0cb6098c170427184e20c6c1a0866903c2102c0a98055049e1f3a1a0c31b03be093c0a984ab04c601541328ceb03e2061c3e784e507fe102c4ba8847092d09c61a08313135e09c40a9805503be093c20587ce868326ac13186ff1012244a19fc11b12590cf643483110e1a2892176c6cf09850a9e1de82a685bf2a8c4f542c18582294416f414783be19da03fc07f028e103a174c1b50e750b862d4826519d607c406b42df84262e62160c213191103463748a070c820342153c25d15490a260938c4282af1ebc3e38156850716544a98c5484e319a459942658cca192c675426380b6196c4d5815304b61b54333866500aa26bc39b88e30f9d04b63748541025a1dec2b386250a9d08363ad8c50841716a440241f9921e1d3447d41c78ec62dca0d7c9131b4a2024687415799f6055a0c5c2ff000a10020c0c953092505ae66c812a82af339465641358d8607242f9412d8dd21b7a095c7b511a5049e60287ea822b0fa418e40ff9a32230a07bc923121623f206dc3c9077a15fa06bc4e5137d016e3b1805a817f12a46bf405b80b621942b685a900aa03fc05f831701ee0c4c42783c9072206045ab8ab0817f016c2d48865017e179438285ed117e26ac46a80db136102fe0b7805b10ca16a412d86e900aa2f4408a85a900b621942b680ff17a2096c3748055017e26bc397890f022624b45cb80d7103e1f0464d8d1312a20f7c2548c70822b26c45088ba314122354259882b07be035c63886c2817f016c2d4856d01fe02fc4d7872f121e1a9c08987ab1259044e4d789611006046c3a68cd081ff1ba42918126817f016c43285a917a205bc12d8055088203fc63280bf09b20b0439a8ac481ff16a42b686e90eba049c0e9897d135e25843a6828881ef0c5c42c40db90ca16a44a2885081af096c04289e710b604b42a540cf84ca150a02dc05b06260c5c2b589ae80b71d8c02d80db073a0e241c3838301ae03dc06785a91009033e4fd88750b52096c3748055019e26bc48780ff0e0a2e544d581a702a6233207fc5a904b62a940c089ab137e05dc0bc882706762a6c0d340f780b6036c1cf839b0706044406b40db8ec6036a068c6271ab5033e4d889fb10ea096c02a8589010226ac4d789b70e0a25bc56180d1019e03fc07b40db80b621d406b89c70b52214406d89ab07922f640e281c9120e2934259876b135d036e2d484b101b504460e281c90946293206dcbd910a20f244f040d181a2))))) (q (q (q (ReplayFast.packedGroup 6 0x78c3f88d31029909f6043836d141909c60868a4c84d309744d28121011e0bcc33182690342080c10483c715c109a64d281210d1d097e54c8a36826b014c22e87cb02690966302844480630b340184247805e1c82109c3170e85083659884f10296325451189ab110e306c0878bc483e301241e880ee83db05bc33489530ad62fc4409881515b2103c471840083d7269411e841915b210020f2c16f135e32ac12a8dc10cd2254c44b8cab041a1f2c325864d0dc235342ca89790be5078e66d8ced0b5d074e41c84c483470c3c1de8a4c832300fc5a540b5934a0e8c14080b482af016c675414d932a350c41b407f9356306c443807e825305bc02141118ce220e2021c04300aa04440a98129049e1622094c9b10ad6204c40a8d0f049e2332088c1111356010c49589b112a619a429d8191096601544d2856b17420c5c56c81710265048e4d886690da504460218111135624ac4d280550ad61dac18b84b30432088c56c86c3081203ba088c133134901964d8897700c9043e1448cda821326ac4438c1b192a30943fa8c050fd5017e3f5805e820f2bdc32940fb9a321a344f240f990ce191203fcc050a25010e1ff81df0086249c1ff89a500aa01fc6498271134a0e8418d8a1305a2132203fc3ff008626ac4938c93071201fc189808109360962073c7970b9e352202fcc431aa1010e1ff804303be26aa021c3ff03c21d8c02a805f0c96010a02fc8e304321f3c0aa8be3008501664578de514ed010e021853b0a72017c41c89a5029a2e8468c8b310ebe1da41ff85b30cd62edc278879712c6333c2e7897b1a92134432b806902d605bc66c8763121e01542f4805908a611746728ced194634746998d97132e2a6c6298adb03c226942d9823d1b7232ac0d38de501f607844d2810701f2039c071807b008215f42bd861b0f322c944218d4b085103ee36180cf0be202bc0884059934a2e840f08705047a1d8c48781ed14ea01643e787bf02aa18ec35886af14c229f4002804114f235f2067c6c30392071444f813502121a3a02cc9a51742041c07c810f17f2039c07185f300f60104272857d14361612021c3ff0086077c4d540438ec6033c02181eb0b6a00e40fc4043819e0ffc10782190ec6238c0a689a500aa1f3c0a4814f01f60c6c1d080bb17f21a3c094817307a61b0c02c81990246010c33a412987fe269407d83a1019e083c05d8bf904321d8c47180550f9e0524347889f000a054c0aa812900be243c3c283df196624a4491840707fe07844d280bb029a20d41078763039a04440fc81d30a6e1e6c3ce8a6110ce217445b88b9116626f4342863f12da09a417f412984421b0a092c89f01de047c297814912b101664d283a100b2110c4c98dba822326941d0831b063e01ec091856481f7033c1ff821900be1d8c47180550f9e054c0f0815517c6052441a890f01f621ec5318353109a219c42e8a4703a614dc08881731052209c351833b0d5e29f2088c90f00aa069c2038785124624a43ce89bd093a22cc4b6834b103a1a8a07dc9a5113e14bc05680ee819f017c3b1890f03e2191c32580cf0b6a2eec3a687230426130429f84e7097e1e643ce88410f4e261a067c1750c9607c43b1814d07fe07844d28055019e21ec1a884e510ae0c6c05784af14360bc4182831f00f603ec11e89a481f7159401989c50251033e1ff89a502ea015444f80cf074205c2067c14d00be333c1ff8b31134a1d7c61b8aa10f2e173c6a48d190c8e01a418984a9113e33643da81750c9607c43b4896312f6134432b8763121e015406783d308a6006c092886b075e0e9c41780fb17a21c643cd81111a7a04d424c8041049a1ccc11e81a2824b0ffc02a8175113e05c2091c9a501ce049409181cb038a06646bb8d8b0662055a094c4c902e20a34094851708d2105a067c9a500aa05c46dc8d4b0ec6243c6cc886b105e03ec29a8de50f421f143e08d890a222f9c481405f87fe01543b6805f0a7207944d283ff047a0154067824702ea078a0f2c9a5075600fc0f088e3047a08643e7815502a605244d5870502de15bc11181c916520bcc0028a61031e18ec04883131339078e4d2803f075601640f38bad13b602da067c1750c96017c29d80a509ca017c4d28055047a269401f889f175601e44e186c3020e2dea02fc76d134a0eac1ff805504be0f7c44c81e304be0f7c4d283ab007e0ffc02a805f0882033c33a405f84be0f7c3b689a5075600fc1ff805500be319418d80af03ca017c1ff805502ea0fa20f2c8e30432083c3e780e90292053c2978bad04f9078e4d581e503c6054c12e8241035e32cc0ba84110382319450e80af100e0cfc6bb427d84fa02d20abcbaf0a2e105a02fcaa7166226943af8c37168a2a840a68c05181e2f2c6a986cf1b72221c12f889b11322d7444b83df07fe1e5c6158d4915ae1db41d5803f00be34640f080551a9610444718219041e101c65987cf1756016467d87c70f8205540a98149029e01ec03c8ce50626213460d89890fd6195c3fa8cd50ce2108460d88871bca36642548827105229ac6c486a1176e1ac42898c0319b6055c07f4421913e12a4297871901520cd46b24411934a0eac0ba840f06a6227c0b8440d87a6090212fc25f0582103412f83ff00aa05d41f4440d8f0a243a1f4cc65134a0eac0f481e7099205c44e28b03067f) (q (ReplayFast.packedGroup 6 0x4de0d2824d0e6504d61e38d3c80bb10fc198404380ba010a096cc1b1021047e6d880a516d1045e0478d82821b21ac5e840f1840e2bfa06fc313185e02fa016c45700a60f1412e80830c260dd4016877081a726942d485c310d2177c2b08a911475033e43c885d10a1029e4d2859d03660ba2052cd290abe009c69840639a521a344c640278fce24cc460401f803e007400c89a5015e1a72003c1e51362001c12a816f078a04d2006c2fd198d001e0f289b1001a009c00384dd0eda1802003c007049e003410a822b045207944d884dd004e077c3f6886b134a247c047889f019e2fe4347804d021a026409b4027800e07944d881df095a023c6bd800d09ba08a411584cb09a6093c01383130b5207c40128b2109e6029c1e480d302862a1c0314027800e07944d881df095a023c6bd800d0456093c4d28121022e0c4c01281e51362003400381df095a023c6bd84cb09a6054c1278d35089a26ec1018201113e0bca012c15b040a0824633400d81be2694078859d03ca26c400381cf0dd2077c2568313091612441ef89af136e009c003824f03ca26c40ef816f095a037c4d28313091619cc11c823b047e1244078859d02a600340128499114e2fbc56e83bb023d003606f800703ca26c40ef84ad134a0c4c245867301e222043b689af02de073c374801702a602940478bc91af6196c16786b5078201ec2b0800d081e2714155804d0f922a6c06a40278eb6243c68988730f0a2b6c49486dd004e04b456381cd0d4e0ba41c2872b0f16155208fca871a6903c60b7800702a607944d881df095a2f240478d7b0d6a196c3748017049e0c4c2458673135e0f0403d800d138a227c5c588b503e2307a06fc00703ca26c40ef83ee81330f740a2406d811e0ef44554007800e26bc64d4007935607944d88099135e037c00389ab00da02643ad81e5136212a426e89af064a269405d8d410c8e0ef412a8d690242068c41888e302920f7c1a082211a2d037e0f280f0813301b432386e703ca26c425489ab0cb6221c60d8ce51bca36e46948d4b0eda350407b8b4519161da44b2868d113e26bc313883117c2238c04c8bcb07be226468c8bd31676337c5ae8aa1063a1e5c6028ac3145e1dec03d8c3f181e2fcc35a8c251876140c4c48657131a04744d28b31023e09544d280ad024206841d5803f05e6037c0a482111a2d047e6a98ccf13fe1fd408f411d8d66191c41a865b13de0ecc691871510be14d204cc6470eda03dc373865b0c4e32cc205883117c224a444c8b5d019a21dc542849480db26bc03681e5136202644d580079682243c3ad86e90cb621a407c8bdb02ee011c1e08b3b12ae15841ef8c530f0a24a420787230db61a9c46485c50ba20a8c003406d83ca01b4078c39d136213740b7832509520ef4632889f1ad2270420082bd06522bba04cc099135d03ae25483bd04aa004c042811d009a2c4a04cc06d134a0e843ad809911c602ec0f289b1064a12a40b781ea81331d6c036817503ca26941d089b1064a12a41de80af113e35a44e184dd047a07ac12a82e11536004c3618c53009a337c67481371aca03c419a8b8680db07944d889ab0cb61db44d7806d11c602640b78ceb04b637043e58a310969026603689af129e0fac3f18bcb0eda32cc6a58aa7176e07944d58887183633946f28db91a522cc40a58c95184a30ec346809903ca26bc036876d11c626941d589b1062612a40b780ad03d502666678839121e1aec61a8d030f0a263444c889b16ba026408f81270fe9026650b87a9019901b63b68d4b183626ac4438bb707f21da44b28aa703ca33946f28db91a52192c3268bcb07d61e5c61f868d00da16a44be8d19051a36e40f28aa702ea01b43b6864d0c9616a44be89b1176e0fe41f58797187e2f2c6c48c1b1356221c3b489651bca05346dc81e5154e01b43b689b10c020eac01f81750952227c056823d04aa07c407589c305e610043618b6d13aa026454d804d123a0504481878707be2a2a0a6cb2f029632546128c3b0a060532146cccf107218044bd8989168a195c666898d192a309461d811f0fea30143f5428980921b0a0a6c3eb154e2edc5e5814b192a309468c8313095234a444f8255029a2edc0a58aa7180a1faa0a6c7f50d9a0a04698814d0cae26520a6cd991a961a346948d19050234c46a188af16ce36842d48b85163e0f246b489c30d8626b4024814c8503339466a8110829b13fc576411f99ca30d468c8d29022233646988ced1a8610a420f8ca3107103ae03c811f01d501b63468bb707f20fac3cb8c3f179626bc6a58c1b1356221c3b4896519ca37946948b31029632546128c3b0a060a045db83f907d61e5c61f8c1b1356221c3b4896517962cc40a58c95184a30ec28189a50d1a36244d78d4b1b323394694803f00da2694598868d179619343258d4b1356221c60d8ce51a522de408d8b4515ae1fcc60287f50a261b3466a8cdb03c61fc467688c1131a34c42af84291a7e34b458a86e1097901b668c814d047a1b442c9806d0a2a2c2c602852b18061fac4c487f50cae335408887b28503333c41c84d1186a340c4c682811a3219c46988d430852107c6518ced19b21fd460287ea8503243c326864b0eda046c51a8bd5142e22643d28b3c829b346459889a50d1a33946948b4515ae1fcc60287f50a261b3466a811119b6) (ReplayFast.packedGroup 6 0x225c4f78bf104b61f2c102403d800e26c40218485008601bc4d88325164e26ac05c89af0012189c3738007030a246c59d855106422b1451786831586083c3b1854f007a01ec05d8009033a0e84070403d8a5200f2021c00700860b044d84043935e002448d89a50a5201bc4d88325164e26ac05c8b411676011c2a78763007b21a43cd400980de26bc00381850012114c59d80630cd2010c44b844108760afc1628bf1014e00f4003818508a601bc0218441048626bc59d80630cd2225c1bb82130de21ba45f8876d0072095400d8dc10fbe29345a783c917a2036c389885f1026103c41a815719d62ae4383850710e21f942e68a5a807b269411e83ab14d200fc056803d01c22ca4559814f0356342412040a79356093c0a98a9918c6345a021c0630086001c3b680ab135e18e401c80a7034a220446b80ad047a114c0c2841903d612a403b40ab8086018c00380a7135e00e444088d7015a08f43b683bd0b7230bc03b40a78086018c0038669135e002459d8185134a280c37480a7049e100c5e3829d0286220445485c70a9e23bc3d68ac6814f018c4d2804310d21ba44d58abf102a204c2d640438086029c037813300c626bc18b84890ad5029e0038009008602b4037823d00c61db401c89af00ba029c0868076814f001c4d7806f0012018c021805d015a1db401c886917a22b9c03b405d84aa02b40998121047a1db42298039030a12a40f4813500ba079c25480ad047a09541de80eb014d017602e812501de01340a48a9d0991029e3e5814c8087018c3b68669135e2cec4d288690156010c05383170ad5029e055808f0962001c0048b5f02a61db401c89a510d22f4412a88e7014e28dc0fa8223088e04ea021c1530086077c66540ab9356029e4d78b3b00c619a43b689a510d2010a03bc89703d9010e487804280c7001c229806f030a26c42548063088210ec15f82c506262bba031c9b100de02ac03181df07dd018e4d88313176e0fe43b48c1b1356221c4b28ccf135e01bc0048b3b1362001c487876d00ca2cc42788797187e25ec41c806300de001c03b80aa80c733944c480a7015602b411e8d890c7a086403480e719b233543f88c3900c6029427e80bf136212a404084530aa2135463a843f087a08f44d88b6307422c740718ad10066274205fcd4b115e36646f28bf91a9634a45bc8ba1083e10643298b1113d902ae037876d014e26c44d280ab13560cb459340ab935e243c59d8064814f001c30189b10012001c037876d135e243c59d89ab00ca26940568313014726c412a89a5024a013425480810146269411e8255136212a42298125009a178457740a395de1d544e840658cb621a4021cb41014500260048065135e010c516881510260462021c0ab00de001c3b689af030a010c0ef80bf1102283c4ad83910faa029c0d840bf8156001c01c806f135e03f44878a3f174d02ae0038039135e254c4d58c55102620540f780ab081e147c1414009936201bc0048313164d002603289b1017e26ac0038185135e01bc12a80ad0266079c0f48009110208f4382865b03de03e4021876d00720c4c06f886b10d22fe409f886910d634ac462828b1aee008209fc6b712b6155c3c0846c81bf220405680070b72214205fc065135e2cec09f406580de001c4d780bf028a05f403280ad137222544da8a99145a000440a811880cb02fc0a2817d135e01944d2814510d2077c06f8a3680cb019451b800700de07740ed824082fb26bc003876d007205f444a8a2d0dfa20541dc417d811e26bc33484b11122254c4d286e910d22f44129821306be0dbc0d981b10ace074206fc0070eda00e45e889af04aa037c0324145935e02fc4d5895318aa204c40a83b8817f01bc4d880bf06262c9a05fc9b1062605144d280070eda02b411e8039021a26c40038255017d05164d884a9028905d628981e2828b26ac003806f13620c4c24581e903ce09044d789b106262d0432d848f136e011c5ed40a9809a05f2037c00709b626c426f89af040e0514201875912a608740c2803900de220410185d480df001c01c84df09b626c410381450eb212c4229822b099a135c112821d042a061403780070072137c4348bed03c901be4d2806f0151051600384db135e26ac0a284b30ed5051600381450072220446b81f1034a17fc229822b030a07aa0a2c00709be26bc26d89b10eb207c44d58039040e114c11584cd09ae089410e8215030a164405484b30ed502a60778b610292051414c85c1084602a2077c1210ae211c46b280ef01520134184817505e604345738311079229ca0f8c00709be136c4d88669135e00e42298953045608740c289a510d218dc31c8bed079207c43e588971711081e00384db136226bc5168813102a0ee2102cdc1034504f64008b7e809301244ac405b8dce19a4434833d027a016c2ef410d95ce043420c420389622d7c0a984530286345c507830b0f021df444e41e589622b64047825d02e6054c22980d500361efc5a187df149a072c6c181030c6e09a20e7c29306c106ce39f87d508d5069643583a10ba905d656c8b0d0835056e6678ce5107233220a6c2f30526107209bccd9187101de4d8817307a612a4029804f078a0f2c1958c8f0626017444f8c2f01022d941b8849906ce0ccc01a814f00ee04dc4ac414380aa16220a0c6190069))) (q (ReplayFast.packedGroup 6 0x216442e8d23015626f2037cbb700fe336c40b8d511a3a0fea033c4dd0266079c0f4823d02de02bc18d83a1007e31941c580b51606271456a831901ea05c2032c76d121e2e4c032878480af333c09b402b8fb600aa01cc007024600e44a2800c809f159c1e04039801a001c01c84d9024500e601c89ab000e24ac006831b0742284a01cc9ab000e24ac00682d104cd00360068007009e048c0dc876304ba21ec1a981a703aa2a6c0a987cf035e01344e2803900ae192c032c64d0171015e3b1890f11f607e444d85b714b61e0c531404f801a001c44a8122805f1d8c2db85b50dc207e2006c0070eb20d4c006839502310036003847b16621d7c5538bcb17a6259c3cb8c3f13560d1c6f28c311a321d641a9806515ae221c0058c1b12ca03e46a5845d009e36e40d380a7124624a45db80bf02962d1464a87f300b630943fa85030d9a195c033806f000e26ac032845d00a624ac0178a75001a1ce41e2830d09520a6c5298057048d01be667816b19b205bc0398be5047a370420c8b1100de347440b8c050a2501ce5538b310ebe2f4c4b38bb7029632546128ad70fe61fd46678cd91a3233fc40b8d1d1a66365c4cb842910fe301427d406f9b3236246cf40678eb20d4c43d83b110ae14d440485b7177607e2028c4a504c20142017c03f000e0ad4017847b02da275c11e8bfe809f001c3ac847b00ca26ac495817307a6013c48c804504aa019c1898bd900420b2413d886b1aed0196003875906a601941ca811880cb019456b800708f62cc43af8aa717962f4c4b38797187e26ac1a38de5186234643ac835310723394443800b1836259407c8d4b00de019400389ab09b624aa037cdb9034e2a6c4918929014e2edc0a58c9500b6309428189890cae02fc5a287f30fea0a040378b6f02de09546e087cb00d6263c05d8aa716621d7c5e98967176e052c64a8c2515ae1fcc3fa89cf180a2c4403940bb999e336461c8d1d1a66365c214887f1aa23014289406f96621d7c5e989670f2e30fc0a58c9500b6346460d8c251356221c5a287f30fea0a04672800b12ca140c4c48657041a02ec03740bf8eb20d4c43d89ab0cb616cc69080cf0b021c14404849d081e1a9441a861481772cc46728362814f001c3238383014e14940b7825500aa0e3c04ec1cd0add0196003847b02521d24003847b02522b5c598875f154e2f2c5e989670f2e30fc4d583471bca30c468c875906a63394443800b1836259449580f91a9636640328db9034e2a6c4918929014e2edc0a58c9500b602ec28186cd050205bc12a8dc10cae1f2c0358c05131e0274022823d176e2b5c618847b16622a9c6a5803f139e120c5888b4500e502766678cd9187234746998d97085221fc41f8d890a2603fc5a288e918be16cc3828473013901ce0ba8072814f1d6432383830b6e22c2032cd99000e11ec0948b310ebe2a9c5e58bd312ce1e5c61f89ab068e37946188d190eb20d4c43d883919ca221c0058c1b12ca196c4958d4b02e60f4c229801b00ca08f448c8045026637040f481e711762f646a4806b048221ac2818ccf02b6106434789891622195c4c780a70eb22f64435885d12560c4c1a98c3110f6196c07c86e70bbe1a54523807b17c6055408240a7976e01a466c8c391a3a34cc6cb88af017e114c1e9887f107e029c2c087050952209c34f841a817f26643298d8913d902ee03481328173139450d82f08157255c3bd40a795ae2d146028512814726ac0a9853c80ef2d0c0e08a9b1af101ce68c8d1d1b122bca037cd1d10fe34cc6cb89970851019e26d8ce880cb23cc47b87c90e82103a031c65b13620c6c26e86e902f2142413286ff0c9a000444c84c90e16278c3a7405d8a7217dc04e405b9356306c44389428087243c2d48869137e2024406840f1a1e16940fc403d8dd20c8c131838680731f343e8829d166900264d2852704b1001e00380390012114c0c2825507a626c433489af12a60f7c5f883d9062e37046bf801b0fbe0214138835d080a112201cc043047a001c00483d707aa275c1e989b10cd226bc1ec831700721d6401e810d00ed010e4d2803d800e00241e989b10cd2010c1ec83170c6e00f41e48c2e80870ef41878c2f007b001c004825507a626c433489af12a60f7c5f88d7e805726bc4f480730a9d002600389af00121b9c313805b12a6114c031802b0012350401e402b9356093c0a984b1083624d4377802b01e100f64d7805b12a619a4003803d00ba010c056889704262fc43b18039047a01dc0868637079209546b48d7e80bb018c00385fd0012018c02d804300de001c6a0831300b9018e4d78b830011016e0378007136212a402d80631356093c5938153178e077c1aa81f280c726c4254806f000e0c4c64782e103d209040378763135e002448d8b3b008626c4189805b015a001c0328d410145016e0048b83135d010e031800708a600f402189af12a619a44d285a9001201bc0c2876d00b6225c3b9844117e2321433a8923058a029c08e86c880b7254c4d285a90c4e246c2948a1f10d2016c51988a10c1a0d3c13c85b080c700245c189ae8087010c4d8806f000e0c4c2548c8f05c207a4120404380de269401e89b100ce16a400489af01a6246c2948a1f0ec621a40b48665055a28cc06882ff05422cec364403d800e00e422989af007a254c3348009030a) (q (ReplayFast.packedGroup 6 0x245430c877d00f221441d780c70d3208dc21a815f03b60a9427083e709c5034609289b1135e225c4a9800318820b1c46d88d9062e12cc043836d077a0d7a05ec9af121e1db409289b1016e225c18b8003017605bc56d84b115ea2b644e140b7824a26c44d78897047a05bc05b88da817704944d889af112e254c11e816f058e02de0568af0812f0bbc18a8c4c80eb0a0432b80d0807f1f2c179400b9b3a13ac6d980bc800705bc00181c9012d000e0018125136226bc44b89ab008219844a98bf111b60c5c005857116c9002e0b78038800726ac0018125136225dc4518793135d000e4d781251356075c4d588871836000c5db83f901563664672812513622a9c0068c471a3226bc6c480411a521a340a68d4b0016333c41c81190c1e26243cb8657179630fc4c6816d17ee2e1464a815b14462a0c02b88af1a3a1dbc69689a3162e36346ce8db300ee13ac039881b0176142c4978d51188630143f5400b875604944d880d9007e05344d788971356198446d83170082254c5f88d890eda34640018bb707f236640058ce5110e306c006823d02de2a9c6238839121e04644c48adb0f2e195c5e58c3f17ee05b464a8a230502043c6dc8a6916921dcc22089c70c52211430c807918ae0bd44e180750202053c0d680b6821f352c3468d29131a2e1454188af0ede268c5e5816d00fe13ac03987fd1b6636746c68b171a5a34740878c38829b04944d889af112e26ac330804112a62fc43b6890f15b604ca0a3c1c9012d04ce0b782550f96081208cc1d919fa13c2001c1251356000c0a689ae80071db409289b11356198400689af028e000c21a8ae4800726bc4888125136226ac3b5896b12e6198431389531a4a18641a6889711b6204c40a84ed18fa248c49088cb0232055c4d78911024a26c444b89530c4e232c330876d15b604cc5f882af0ef6000c35a81a082af1bcc32a855910ba1afa08cc1251362225c330876d028e236c18b891115b6254c5f8800d075601e408c843515c9046601f81251362189c4a98661047a04cc05681190007066c0018b4d086e0bca04bc2550511002e09289b11356002c45189770f2626ba005c1251356002c0eb89ae801734640ab84391b7236643bc8ce5024a26c44d58661110e306c553800d188e26bc6c486d31a521a3404b8ccf10722f2c005860f1312195c4c681690726055a0b4cd4b02d2051c5c289cb176e1e5c61f8bf702b62a0c457876f134601fc27580730ffa36cc6ce81711b19025e09289b1135619844d7889711b60c5c4a9815708721de40a383ab007e08f40b782e705b60b8c04b8b6d0322067c03c83350c52270c2d8842d19dd05c658b8d2d1a3a015c5118c9502db052c67e8ccc81a334a434680d082d31d7c67e8c8a82b318e45a24147828e26c20abc00d15c905364d8880106b1051e44b8142812f0b9c1718c17012e303403cc07906da0d120a2ccd501f1050e6ab86491362254c6ab86431a9904fe0f086610a6104ee1768056826f190c513413584aa2f72014c9b11016228c01440d1931a034205fccd709fa02fa099c149085e1702094c9af198a1cbc487811281bf263c58b8b851b1a268c6ce8db301bd03860578d8d00de02cc0704125801a29c2091c9a30691048603d8ba8823b1dbc6d887fd131e2c5c5c28d8d016a367431a41199ada298437b85150d0904365e08b328213167c58f410584fe0bca07fc81b00d903a662f810b143101b603680e8813f054c25588330836027a07ec7e7107103e6681883881eb03d417d40f7878e2a2207ac37906fa26ea078cd991b6236cc6d48dab1552367421789c881a32e14068400d801a26ba077c9c314960bca067c07f019d03ae55389ca81bf01bc06f40e980ce13da00fcaa7003d03964c68671170a2a0c4cf88af189d035e2d480d680b326345418b8500b1037e06f84f681c728e403340e19b6213ac06fc7fd00cd034654180d081a733944c4883881a3267c457807f0ede033e2758db1017902fe4cf876f00fe36c427b80bd8ffa01ca05dc9371b5d02d628289a0816714146d140af96ce2682055c76912c9002e0058964814f1da44b1407f9bc624f203bcde3128101ce6f1893e80df379449e406d9bca2502033cde5127d019605e82de80c7113c4d3402d805a269a02ec9d900ed016e1a189ae804b0564012404385c226c2008c01100d901063308180807b0c4c5b14039952a269a019c9271555007e0598966801b00e464d800c802727f4566400d800e048c00689450072004c00389ab0df20b4c2b1889b00c9004e00f816f000e014c11e800d0246095426e8013177e19e200fc00d000e048c4a2801e805f2fec2c6401f80721db4003800d1356196c0c0801f0b661c14017804300ba3194031402f803e26ac01c85b3047a001c2c087050cb621ec00683a10246137402281291602039409980e900f601d40f38041006615f417780650002226c2c2401f80721db40038123001a007c26e80070b5221a42578809101a103c0fc8323007a196c0a3401f807200bc00680070072048c0338d19168a322c5538bcb17a6259c3cb8c3f1662354c64a805b0016306c4d5888712ca140c26e81090d9a195c140801f015e08f45fc8b1102522b5c32d81811bca36646dc8d8900de196c01c876d000e21ec37386270c8e2f8462480f7106a1c1c2ef80f909ca) (ReplayFast.packedGroup 6 0x40431086b912962edc1f58573154e042c494814b0f2e09146028c95055e30ac3c482ed12ae25745fb898900ae0a045ac86571a3a058c27c8165170a3544457817c81c3269c0028013134a26bc00b84db135204346a58d8919ca2694434875900e236646dc82531072333c5978c051a32311c3af81190c1e262432b80b11a522f2c08080eb18be30ac070410d935e243c3ac88690e5e1d74547861102ae04a43d4894a820305bc0a340a5802e136c4d289a900261d6418989af121e21a412989ab02ee029443d8bd902f2166c489876503f2269c272874d04e609dc13a87171296063c122892907820abc03d85bd0ace26dc4ab895d08aa18cc52b85d1117a0aa45a340a5934e00144d7801709b626a40098d4b1b121a346948ce51072311c66789ab110e2cbc3af8c1b0156183c4c489a510d21d640388d991b72094c60280b1187e2fdc61a8d03131a2e146678ce5188e1d7c0588c3f17ee30d40b78bcb01d6303c5118cd900ae0294457876f010e01bc27580670ffa36c40a38c5e802f005c64783dd134e03364eb82550465020e694868d075901c63ad8500802713744d3816f15d5002643789af12c21cbc4878a5502ae15a4009400580120012016c0c70b3e12ea004c9a702de00da002c005001226941e289a9135621bc2b6829b0cc2255440089af172e2b4c189836f159100264d789ab0012136c0028071005a26ac00487b7194d01c64d58009134a031c2d484db1502269a016c9ab02ba00264d28005135200b40388179001101c64d289a9000a00b44878763142e1cbc0db86fb12c215b403889a7135205a40414071819a1d744be82d702ae188432e890305b20bac5428684805b1cbc4378763121e168c0ab855b120500263978961134a21bc2b6890f0336055c39389fd0c42151c3b08819174a148c28e4005935e00240ce8191030226a426d89a5134e001406385a914fd00164d3845709b62694434870d000a061c4d3400595fa093c0c28245000a202c0c98101021a13a2002c313095a00b413e8a3f1456067c0d88005138601c20cfc15311d906760c8800909b61f0a0cdc9a50a4e092c222419392a6202c0bc8b8d020226420c8c9af032226a44d580410195064600484db062618f20c3c1c7000d060600489a9030213644d289a718f216a4003880b137d0606004815d8636136431e4125934a15842f740e197ee049202dc76300b5002600480cb862612a4064c9a700a609545f48b64810705bc59b4009935e26a40048041037226aa004c90f134a020c0ae89a701c2002426e816f11be032406580a082bb21a43b18bd911f6169c2d1874c81c3020c4d489a5135605744d3800901c10576434876302f22f642d381f881c305bc59b4083934e269404180e10012020c26e8bc30192032c05040e18212166c25d40a1938a2532041c187030234640048c47199e306c597875f135226ac44380ab0c1e269459b81790ec621a45ec85a7179603ac3cb8b5517ee134432b825500a61d34231859b0b1e02842b7822d02ba2a9c0cb87bf0106072c6028bb7181e052c51187eb19b205ac62188171a3a05940b18d4b115e143c0048aa30ec6243c4818bcb134a166c11684d310d22f645a28c471b7236240c5817501c2233c6d5418b8ec626944348d19199e2cbc49884fb053615c45ad8afb026216ec17984270f360cbc18082b2830300244d28187166e0422004c9a90012001c4d34169800e269a004c9a7135e06e448789a5038e0c6c4d486e913562d0432d8169059e01141df82550ca2187426e816f0ec621a447d88fd1132226c54d89e30b422b0c004818a82d326ac4d289a902d2193432d8b41121e1ba447a874d0ac2251c1e086a70d5e153a0bec93102eb2c5c65889a300de13ac03387fd1b1202d20b8c64d0ece23ea0b6c931110505a6487875b079a2e4c19180d682cb1a3461641638d1a263a070c98f162e2e14070415f809a0352025c04b134d055e437889911360bc43b08b908097072402581bc8093225c2948869193e1d8c36d831109d9006600c8048829b26ec09fc3b718d503c61da80f0817f336402b80be826f1d8c48b8982824b30d4072411f922e04dc64f410990fa0422072cd190d1a0392061c19301850476696811c810734e469d837b00d60e04041846100c5046605880a6821f20045de410182ca058c2d3884a81e30e6c1cc40bf9a52347405280be81c7031415b40d98fee244a068cd8d0166021c06f806f1b3213dc38e80e2819f047c3fe40bf9a5a02fa03bcd8f00ed02f63ad8a9e81770a0402c40b797da2f4447340779b32268c6ce8db300ee13ac6368072816b36c438e80f0815f02d406740ad99ca074a043c0af13461c746cc40799016244a03ac9a31921016e49d8bbc805734640698074801b26c4409862c8007000c09289b1100202da001c9af024a000c12789b1112e00340158087136212c409f862b11b500ae0b7800d0006054c127845d1866086c52082f3001a000c09289b1016e0bdc0e7400d824a26c44d7889712a6000c05e830b010e0db40068927005604944d880b7062e02ec3b689af112e254c001823d02de2adc64380ad15e1003605e80d101760db40018087024a26c405b83170962360c6048299053a239c006824f02a61db418589af112e254c11e816f121e2b6c3e780550fa21f6c2a7805b13fa)))) (q (q (ReplayFast.packedGroup 6 0x29bc00281e1158e1d2c59c81b50ace2fd42eb85231a9900264d2802100121b044d48009000e269a00bc017136100260dc8008802f15d43b1810e801326a44d589a5004215b4437800503c226bc4b0872f121e00b44f980090c661d8c0db801706262ba41b782b111161ac413585bf0d0a119c42a86210792351c25488208013269400289a9004226ac0168a05001200c2016c1d7135d00263b18179001100860168005044a00b4002821f006e00840168005140a00fa016c02d134a00844d489a7000e02bc00281df135626bc4d3800702f21d8c48780a501ae059c044402d800a00b40ef89a9134e018c03f89af1b12024c5a28aa702de1d8c4d2886900a609540f0803902021b0c0e58051134e014c12a816f00c6040401c845d1352001401681e703be26bc487807f0ec6269443481e1018e275c5198297012a0f1404840518e2e08fc0cb8bb7018601fc6a58c471352001401681df165e1d7c60280b1187e2fdc6678d19134e2f2c07582d502d633644d588871836052c3f58c43102e34740b288af00c601ac02881190c1e134432b80210082243c3b189a510d236e44c08d990ede209c41580df03162152061c45d00a60a6c1e28253012326ac2548a53012202143518b7d01dd0256413882b10a5024e08489a480ff269c062802d0e2e00144d28763135e243c4d3816f14ba014c12a807f0d86030c2644063819600b2018c9a702de095411383c500a60c4c0f381e914ba031436280f1152e0e7c0318161093212841b58ca51ad20a3c14a89c30062070417980950126131a05fc14702c6346468e80830a1e34a4696868d176a3624039c0d1135d00b64d889a9135e254c0108897121e00140f089a510d21d8c3698c9d192e154c4d38c450966084c01f83e3140209f410d802d12fe07f468a403f935e00140f089a90da636240394021817e00840ae4035818e16a438b402187a6269400281e903ce2814462817b135e269c22b890f028200fc4d481df135605e43b6851b00821d3421f803d0042269400281e903ce05044d481df135605e44d781e10b3e28fc2c0803513021c3c16e8168806b26ac2c089af11da2cec0aa80470226159c35885f51576208c2cb40219546370412a8053004206645cd8b7701ba00d408282ee82d32984318415d819602fa0a0c303028206da05fc9a9000a269c0b78255004200dc0f089af135626c44a983c50536271c05f41479a521a34541414381f601da09dcaa703fd03ee69480fa8113103c3b1890f10d2343c2d281f880ff117404482970c3201fa011c165115e3664498816d19621a346c480de800b26940028023135202bc00389a6815f082c4d8400b915e143c6c4800a80ff1f74353400b9b1a02cc05780870e3a01fc6cc800a824f023c2588d7a8047008c4d4411f92361c8c3ca4117947e2d1205fc89702b902de597814b154e311c0938c4280c3169c3ac8869136226bc4a9800d05e20a7c3108397145e16f40304023934a00144d7802313621d5c40589bf0b4e168c5e086d8804726944d78869000a050c011875904a61d644d884b1134e093c4d7816f10d2254c05f874709be271c1888a37011e19846bd80b7001a1ad406385a7028d02fe3ac89b10962269c4d7816f10d2254c64e890f112e2a6c57a89c7146e023c099826f0cc202dc1888813018e169c2c782f1048a18841574023934e050c4d7816f1b12008c4d3816f006d008e4d3824f046a269422c88df0962054c3468005154e301405f8bb90e8e008c4e3818d02720c5409d8117164102fe694883919ca311c6678b2f0ebe269c5e580eb0f2e029c307898918562fdc61a8d03131a303c3ac89a510d2094c12789b11b72327444b807115362c6c6cc8db71002047c62f8d19176e052c17680be828f1cc4178824519c504ee127823511be04ec0a3415d9362154c1098ac882af26c44a9837e828700144d889ab0cc226944d789a702de21a44a98d890ec6243c44b8adb17e2084c03982530036370456c82f30616011c0894073934e2a9c3468d29188e333c597875f179603ac3cb80a70c1e30fc5fb84d11356075c68c8657131a26c44a9866115c6366444b821317e21d8c4d288691b72050c5db814b192a288c0b58a8309fa032402b82531a3a020c3b7808700fe13ac03987fd1b62040462f414788a606540c6843b12022cfa09dc9f514fd04de2b385f514bd04a64f18ac2823b0ab41368a3305fd044e4d789f705fe1cac600403f84ae0f0a00bc9af121e21a45d2872f0a46044a004c7f70011001600b89a5000a05ec26d89a70036040412a845914622c82002c0170eb200144d288690b3226a44d3810104aa28dc0b78661135e370c3ac81a917b62a6c44f830b007d016e3ac805b026e291408f87a90afd005e4d28005002e26a44d3820b000d04364d3820b000d042e68e8165115e34a4346811c81c319846e189ae802f1d6c00289a7135e243c44b8adf166d00164d489a5000a005c23d8007134d005e26e8016814b226c5c94017863618f44d280050eb6005c4d7890f06420f7c0b88b9301ad005e00289a9000e269a009c14b0275001600280130eb2269443485dd168a26bc1298d4b1b12311c41c8ce513522cbc3af801709b636e4038890f1b320294128810d1a32038443d8bd90b36244c6d28765101207e4272874d09da07dc62289a71796) (q (ReplayFast.packedGroup 6 0x22242e4847c8027006c6dc8013001220e46728c47199e2cbc3af80050016301408c860f131226a40ef80b1187e2fdc61a8d03002226944d78d1902b6058c3ad8d891356221c60d8a0503c221a400f8253134e091437b87030e2e2edc03480c5005a015c6a58c431a3a2e146a88165126205b445780728043159c584401b801220e46728c47199e2cbc3af80050016301408c860f131226a40ef80b1187e2fdc61a8d03002226944d78d1902b6058c6c4802100d2015c68e816509fa2edc009890f0eb626ac4438c1b03ce28140f0886910f62f6c00f825302ee0c2c2bc89a7005a09143818c431aa224c466b8717062603144eb8d4b07c205b46c680b3010e02d407f801b08a6040417980e91b7636644c0854d00aa1a8a010c0050016077c4d589a903c2269437b801f921e1d6c4348bdb02ee013a009c0051352002c0ef8011135e01044d54011934a00140f089a90016077c4d58011006226ba008c9a7135e00e4447890f0026002401989a5000a002c50288690eb6094c0ef89ab135205dc6238b2f0ebe30140588c3f17ee34640ad8db9002220e46728ccf0232183c4c48c351a06078412a801f140a193c0348057017e352c2548020803f326452b801f0ace2d141e085cb14de01a401b4039934e002c2548d99134a0014502886900121d6c4d7825303be26ac48789a902ee36246238b2f0ebe30140588c3f17ee34640ad868d002636e40088d291072339466781190c1e262461a8d0303ce078401f8b4500722be402c80211a9500fe00584a91b3234a4004883919ca311c6678b2f0ebe001460281190c1e26244d481df016230fc5fb8c351a061a3468c815b1b1226bc50280131b72004400f8aa900b200846a5403984aa159c2bb813707820dbc5378d6513ad007e12a89a5000a002c502886900121d6c12981df1356243c4d48177188e2cbc3af8c05016230fc5fb8d1902b6004441c8ce5199e04643078989186a340c0f08a57036a159c0dd83c1003e29bc16a8037818a015c6a580be80631bec2b688690eb625844878ba5151e05dc343899b0d0a148c2df87d90dea188408d8ae9107a293a016c9a7179604ea009c0050016077c18989a5002226ac50281e1095202044d789b7008e2f6c18589a704aa35fa008c011002601c44d74013935200140058013134900460058011100226a44d2800503be26ac0f08b1b12aa21bc4d38717048a222c05e40118012311c4d480050016077c597875f180a02c461f8bf71a32056c0a38d291072339466781190c1e262461a8d030d1a26340088db91b3211e44d58887183628144d289a717962a9c07582d500ae3474041850f0042352c02d8bb5176e32c4091814b00be03ea010c9a7140a095407b816f0202031409981a3152e1c5c22681c5047e1b0c076804d1aca1322008c00b000a269424484791352077c00889aa8027077c4d58479091200464d38255135e03845ed830b1afd002e00580051352078436989ae8017004c00589a5000a07844d489b1002e1d6c0ee81db027a00444d340139356002c0eb89ae801726bc4d3800b02a600140ee81db004226c4009821f042e229454d8af50f9e271c258808f009a025a005c9af134e2a9c694868d001234646238b2f0ebe2f2c075879716aa2fdc0ad8a831072339466789a91356221c60d80ab0c1e262432b898d1362269401081511b7200140f08953114a225c3b58bf11536248c494896b16b2002c01089b1114a2a6c00281e1112e26a44a98bf1134e04cc6a5400b80162ed402b8a23192a1aa409981588043004c002802103b6085c0ee821f006d008601689a71b3234a434680091a32311c597875f179603ac3cb8b5517ee056c541883919ca333c4d489ab110e306c055860f1312195c4c6801309be352c457850f134a17fc5a289b1000a0784553801b135e30146e18c0f025e288c35480570fd62ed46218cb11aa2050a009c9a702de004c4d880210ff600244d48955134a15b400281e11596005c0a8875b09ea26ac4b8896914021574062803113621fec00281e11352255427a8009134a05444b8856d12d2157456589ab0eb622144168ac0806320ac4168a15054d00864d38005004207740ed89b11352004c4d281e1002e1fe4008c011077a023c2094021934e26ac0b7875b136226a44d28151000a078400989550ada21bc40085750b0613d458d88ad12be25cc12a8859046229bc1438687111621dc6b58c7703a21ca4542878f1211004e4d889a5004201e4009803100e226ba018c0050062269c0c281dd03b6280401bc4b1011e06243ef80968063004c4d489ab02ae26ba016c9a91356055c4d74013936226940108079004226c400489a5005a36e43468d291a963464623883919ca333c597875f134e2f2c0758797014e183c4c48657131a30146158c0f17ee056c0a389af0092002c5db8aa700262ed2016c9b1134a001401889ab005a26bc0f08dc28063269c0ed81dd0312357c177402d8d1a34a468c8009107233946238ccf165e1d7c4d38bcb01d61e5c053860f1312195c4c68d99134a008431c8b451a9626ac60d8b5517ee056c0a388af0a1e00b44d288690a5226a437b81250eb200140f0891700c20472016cbb700362a9c0978cff071a354402b810701f632c403b4021935e26c444b890f134a21a4062875904a626a44a989a704aa) (ReplayFast.packedGroup 6 0x8ec01a4039806203b200ac015135d00ce2548425027e10aa018c23b049100be2548a310be615c41e28b4f0f91005600484dd0eda269418984d3099628144d48005134e040412a816f00c600540a980250066244c43d8809005e00d40fb895f048a188466588250062071402e4031824e1ad43bd83c1136e0482017c015134a002450284cb09a61374189876d0092009625589a702de09540808061024e023c226802f004a08040a6401580c62cbc3af8bb709e21e5c4d38aa71796052c64a883b009e311c5fb816f04aa040400484dd0eda26941898d4b09b636e426984cb140a26a46cc89ab1836288c443805b0066244c43d88091a32017c063859f006a07dc4af80b7168a091411d83090c4209d4602803900d2269c0048005056a005422e89a700a605bc12a8101001200144d287cf0ade01940e58285052229b401883ed07e60fd42c683a5022901a60348149038a209402e406980d62cbc3af84f10f2e052c64a883b17ee029c2818a230d9a195c0b18cdb1356221c60d89a5178a34740b288af0a1e05d449880ad1052209c1b9812e80bf2694004805b09ba012202dcb2f0ebe2edc2788797134e2a9c5e5814b192a20ec0278c4717ee029c28189a914461b344d58887183605bc12a8101001213743b689a50626352c26d8db909a6132c5028d991a52227c065868d19ca004c6c48cd5131a2e1402d8b2f0ebe2edc2788797134e2a9c5e5814b192a20ec5fb8cd5003a2c44602899f005a01bc62184eb19b6078c067806680b728c42f982f3005e15fc1db8afb00b6031c2cf80350b4e168c05b8b450476017c60281e3015a10ac07e8ca8805f269c4fc84a9146217cc2b883b70d162d3c1fe802f00b9018e00489a509ba1db44d388e309b6016c2d385a303f101864d3815304aa05bc3e581010be6049c1db80251a69017e2b6896117bd016e4d38101001209540b787cb14622694590404f934e05bc12a800909ba1db44d284db1352001c6d289131012103c68788e300b61c7c06a804d00ae028c4e2804e80b726a44d38007001213743b689a51b4a244c404840f0b52337426d8d0f1252248c5ec885f0dd226ac32d88350d261bfc4de826312ae014202bc923125236944898809081e1db42d48bd910be3374374865b106a1a4c4de895700a31db45ec83c10ef617343108a5b1761013e4d5815304ba12ac3b68cb311c6077c3d88b0f03f6027a025ccbb0ea501264348c58808f169c35e403f8eda244426e84db0eba00fc27687ff113215fc1f287bb120500fe3b6875d18ba14843b6875d122223f43c28c5d1136169c52d87c10eed00ae1e9802a8073269c5538281025606e40968cda806f001c4d3403389ba0362018c28501e900264d789a913620024369866103c228dc4d3402b8572114200fc8010e4a197c1b787448037030405440098012269c00389a8801300244d44017934e05bc09a89d70029004e67281448023097c4d5400d837e269a004c9a7136200240f08661146d00264d789b1112e236c18b895317e2243c4d380090eb62b6c4d2816f188e2cbc3af8bcb01d61e5c0538005001a269c4d88953112e2fc4487875b15b604ca006cd4b0c72005c1888869001a2d1412a87bf15b235f455387cb149a2bec042836d07922f44354835d169e1d944af8c950c4220ec5fb84650022188444b89a70dee190c69b858680232edc1c689b1112e243c3ad8d991b121c9c3bf87d30fa206bc0aa83f7151a36a44798db90055002e4d58c1b110e1312004c9a71362001414d845d00120784524866d0cde19843b089ab0962054c1278403135e07ec0f98415157a0f7c0b7809b011a012c2168b9f14ca16c4628878d0f221c8c33d867d03ee1762004c9af1362254c44b8bf111b60c5c0644005800a00440ef89a5001226c4105800a802326a44d580110016269400489af0036185c009401b935e002400289a91356269437481e1003d004e0bc808902ce02e2008c009134a002c008801309b211ea009c011134a26a400480050016004c4d781e1044608640f481e713561ba401089a702e61d6c48783d30626071c4c98b2d10d210fc6de81771586185c1e089b70ac21c6424f84a51b7e03c40008b9b0b560bc2009c9a5001204344d44011934a002c004820b1361002e00489a9000e269a004c0050016077c4d58013002200243178981006626ba004c9af0062352c00d8d891b32004c5548ccf0012339462389a9000a002c0ef8b2f0ebe30140588c3f17ee30d44d38bcb01d60b5402b8cd9004e26940f089ab1832346468e81651072046430789891a06058c457850f133e011c4db8a050ede36c403687fd1b720f4c66f403180260044002800b03be26ac4d78037001220e46728c47199e2cbc3af80050016301408c860f131226a40ef80b1187e2fdc61a8d03134e2f2c07582d500ae33640138011134a26bc0b18d8903c226ac0098c191a3234740b284fd008e2aa400d8887183628146cc899f0062001400581df134a26bc0f089ab0026011c4db831b0036281404040319b7201bc27b80670ffa36c43b7817900622edc0168c431aa224c43468cd6806f18bc4c0803391ca249c44788dc8063243c3ad87bd023e22dc53d401b800a002c0ef89a5002607844d58dc3135d004e4d78011000a002c0ef89ab135207844d2875b121e004c4b08c730e52))) (q (q (ReplayFast.packedGroup 5 0x95415a845d00a60f1414d82bb02fe2a8c361803b05f1004e4d38255056a05fc116813513ad00064d48887006a352c01f8c47165e1d7c4d38bcb01d61e5c12a80150012366400289a5075205bc67b8c0518561e245fb801719ca010c06981e103be079c16a8c1b081a004c66a8db9004a0004060804d14de1c5c5d986c3156a00840cb8bb7005a012468c83a904aa12a407b8d89004d00060218009099200044d38255002a00fc67b89c51352269401a8b2f1b32352c44380050752005c0f3840d1b7200940bc8c470ebe2f2c0758c0505aa077c60d81e102021db425480f7167600f46c480331a3201140638023176e13b4364876d19ba23e45ec885f0d25008e597875f134e2f2c075879718562fdc3c480d300260a040b18b85154e36640168c4319b62f1468e8165004622bc3b789a300de13dc03387fd1b62109462f8131022e02b2022cd89000a276c00489a7002a095425480f7000236e467b801719ca311c597875f179603ac3cb8c0518562fdc66a878901a6004c0b783a9110e2694537871717660084013802d176e24440cb84ed0d860154023874d05e223fc022861e80931be44b08032808b2a6c0aa8a9c804f36646218cdb178a009c0b18b851a3a0594457876f13460b6c172806f09ee019c3fe8db1084a300c21580ed076e0ce2019c76d163215b4657402599ca311c3af89a7179603ac3cb8255180a30ac5fb82d519aa1e24069801303be306c67b816f020234a425483130d1a03dc6c480250182013438b8bb30d86065c1b88bb7010a00b40198c4300b2336c5e28026804b36243468313095234a426487ef1aca0db419b8b110049010e00489a704aa005401f8cf7046603044e28c8e802f0ad400b4035802a269c0628009000a05bc01a403f9352269c00a8009134a001c3b6803f12262034404840f11c6010c4d289a9134e001c01f891310121bfc131865b0b52002400a876d17b2217c406840f19ba0c5c43d86e9000a015c5a08cb307a6006c220802b165a1f343e482bf0e7a03cc26489b70252014417f87e91a45010e4d580a303be02840c1815e807f00140048015134e26a4003804502de00d64d38c6502020c6c12a84a9077a181c02182bd05de03cc57784c9011601f4193804b066a1f2c1fe8364804b346405d4015935e002426e801509b6269c12a876d134a00fc189891113521bdc6a58db909a6132c502816f004a3694489880909da117c62e85a70a420f3c5eb8055013900964d38101165e1d7c5e580eb0f2e34640048d99134a34a40658025000e339461f8c471b1224145fb80d30cae30146078a2319aa20e443480e5162230bc0428bd10066) (ReplayFast.packedGroup 4 0x2694672875f003e121c0f481e705aa077c0738c051b86006466a890501a6346407c8111131a051c457850f1a32306c6a58d29002a36640028b2f134e2f2c080802d154e09046218db919b62f145da8cb100ea03ec005801d16223624010400b99ca001459789a5060e04bc0ac800a803f00140048015135200dc1d4800c8033254c44b83130eda15b44328b75003e32ba007c17b045e227c12a8453019a026409c814f031a070c00c8055005d003625489a7020209540b780f7046608bc00689d70132003c0a785f3031a040c0e04023818a181c15e82c3099208cc12a89a6802b26940048001002a137403c4015801226a40008481134e28dc4d7800112a6002400289a7000e1db412a84d30996227c240847708fe11bc4d2816f0202003400a800f029e02641798a4d0ae228c41db80db0d162d3c400805d1ace06345cd84c706d20fc408187ce802b269c08080050012095426984cb0002120423b847f08de26944eb8031002a227c4d3808b00fa270c6be89f9089a31ac07683c9169e017200ac2ef060601343618be9038a293406d8801102a204c00a8a0a804303f4085400d934e095414c8d65001a2fa4226835b0071005603d8bcc800326bc00a8009134e00fc00089ab01462e740ef80a107b6030434b4017862612a40f381e9134e)) (q (ReplayFast.packedGroup 3 0x1d2402a8bb8800f001c4d4800d0002055c4d7400d8016269c002801b001600143b98010800f002c4d489a7000e136c002800d057e0b142648001124e0c4c3bc800e801b269c00580050882136c63a400b935e0004038400989b600aa000c0010012269c4d581df146d00060048005002a002c000800d134a038c03c400d9352002c00a8009000a0cac01b80170025002e4d48001001601044d7400b9352002c4d78009000a00541d48001006e2694189876d112e254c48889a70202003456f8adb04aa11d43e5868113160482005c9af000a00240008015135200dc0118d4b165e2edc2788c470d1a12a469488870cc2) (ReplayFast.packedGroup 2 0x1352000400189a68003001c00580011352001426d8028800b000400289a90052001a002c0050016002400683d3001500360058005135200344d589af001e0b1415f84c9000e002c02082cb06ae18f2007c00b134e05ec0028441158900360058001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800a00000004000000000000000009000a000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800a00000004000000000000000009000a000000810200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800a00000004000000000000000009000a000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 85, 87, 100, 103, 174, 205, 207, 219, 235, 250] 0x40008000800a00000004000000000000000009000a000000810200080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
