import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1171bd)) (.fork (leaf 0xda1a432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2b44682d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161bf)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b7)) (leaf 0x1101b9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14e8ec)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4781f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c6586b)) (.fork (leaf 0x110197) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a31461845)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x18c7112ae)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1181f5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x17a2e45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca592)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf61742d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023045f8a1)) (.fork (leaf 0xda19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bf)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11018f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469853)) (.fork (leaf 0x10a16f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x152874)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17a2b45282d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x185703604)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1822c457891)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1578fe)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1686c9590)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023045f8bd)) (.fork (leaf 0xea1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xf21642a819) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bb)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10aa13) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e72a2)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x102139) (leaf 0x1de39c63867)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x184f022aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b3)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2581b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa25449815) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb594)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf61742d81b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13623c45883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x105159) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10f1bd)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1568fc)) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15787e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf616c2981b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c929a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce35c63847)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1646c1580)) (leaf 0x1822c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2b9)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x10915f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(start h 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x18ff1862e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea19431845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023e460881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1696cb29a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x101147) (leaf 0x1da394668ad)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1528f4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4f01e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13625c49883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15687c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca29a)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bd)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x115195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43d86d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c53867)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1857032aa)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21842c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2b5)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1518f2)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x12622c41803) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(start h 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14e86c)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2c45688d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2844f89b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742d855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1a432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xb614c2581b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1161bd)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19402c8246863f234439f431b97d62e5c5368b56861b2994533812685e71f145ee42ef843e088409240ab97ca0ddc0bd84ff09ee02ac039813685db22d45ee42eb844201fa174c4bf097a0492171cbe707460b865268bda85bb26144c7813885b707641b842d98bd212a42ed42d7851a04da169cb11162a0b46182836e859f4034569900e85972c2449e8af48593091c60a824a858f15d45898be485831f9c5ef42bf97d2105c2f8830907f90af65ef8be704a6162411e839903d20274035813685772f8c41c889c806300c45ec42b79276049a11cc23917d10ac650189fd02710a8649e8a7915e90a7648485fd07fd07be61781ee853308c45ab429794e229bc0934295873a2f9a13dce191c5d09de73282911ccd09d65cb89ad04e32484136c9ed18ea279a135c8a517c509a62c7839e84cf1db43b14265a086055482242618dd62f6a12ecf511ecd09667e381531f910946832825084af12a42e8425397ce16241ce4237846e41ba128c23720d908fe11f8be8842b1e1c10a42418e8a31c43a3411197ba1f1408887c2847f100c6248404847b2f7c2c481fe84774034292900e847341642ff905a846f41a40ac906a846b20ec41c8126846326bc11841098212049a118c9ad024d07ce0f98bde845313ec62484fc843b228c5f1421b91a2227a10cc3a117cd085e2e98bea842b050441582138ed61d8a108c789024d080e49089e283ff07b45ef41fd94ea29dc09341fb972e2faa0fcc78714ee1d8a0fbcbdf0fe232043f541f587a20f3409241e387ae0f5409241d9874e0eb409b41d7a116426a0c3c1871d8d07560c38ec483a7061c76141cd830e3b020e1c1871d7d059e0b38ddc8383059c6ed41bf82ce37620dec1671bad06ee0b38dd482ef05dc6e741b982ee37320dbc1771b9506d60bb8dc8836705dc6e3417982f236c20d8c1791b5d06be0bc8dac835b05e46d541ab82f236a20d4c1931a9d069e0c98d4c834b064c6a541a3832635220d0c1831a5906260c48d1c8337062468d418b8316343a0cbc18b1a1905f667f819702fa33c20ccc19719d906563c087ee831b3b644918eda830f3aec0a18ebc830b07a45ef417f94f229ec093417b97ca0dbc01e837682f336940a08da682ef370c6e2816d8f1a2f7c0bb878f17c1059e6e881491ba5058e0b18d8b1af1058e0cc8179032635440c78d43031a34cc0c48d23030e05b40bd817f030a059c0b19099212e32ca0b1c1631981059e0b38cce830b061466c417f82fe339a0bdc17b19ed05b60b68d06830f061c68a41798326063c0c18189031635946b38d551a9e34fc6a08d371a5e3474687819502fa05e46778cf119d6337c0778cdc832b33fc67d8194833335a46bb4197832e336c09d8cdc832f05e466f41958e562f6a0c9cd45028e351a0c7c183031a34c20c1c18f0326060c0be81791a02340c67d8cef19e233ac66f80ed19b9064e0c58d10831f062468f418d831a062c0c38d12831b0624690418b9a12051468541899a2e04fc68c418782da060c682416d82f605b467a417b82fe05ec672417f830a05fc66b4185830a061c84b90951961061e0b18cbe830b059c666418382da05f4679416d82f605b4671417b82fe05ec66a417f82fe060c84a9093195d060e0b18cbc82ff059c665417d82da05e4670416d82f605b4669417b82f605f48499091195905f60b18cba82f7059c664417982da33440bc817b211e4234654417b82c632da0bcc167198905b60b681792122423c655417982c632e20b6ccc702cf2f54661416397a232d20afc00918da002a0adc00918d6002a0acc00918d2002a0aac00918ce002a0a9c00918ba002a0a8c0091886002a0a6c005180e001a0a4c005180a001a0a3c0051806001a0a2c0051802001a0a1c00117fe000a0a0c00117fa000a09fc00117f6000a09dc00117f2000a09ccbd717a62fca09bcbd517a22fc2093cbd317ae2fba092cbd117aa2fb2091cbc5001504865db800a823f2eac005411d94ae002a08dc937000d04664978006822f2494003411591fa000a089c8f9000504463cc8006821f1e4c003410d8e06001a085c6f9000d04263618002820f1ac400341058d5a001a081c6a9000d0406351800681ff1a7c00340fd8ce2000a077c669000503b6333800281d3001c332800481c3001c331800481b7000c32c800081a3000c32b8000819f000c3298000818f000c3278000818b190400440c38c420022060c617001102f62d280088177168c00440b9893a002205bc49b001102ce24b8008815f0ccc00240ab86620012054c32f0009029e195800481470ca4002409f864a001204ec3230009026e1908004812f0ba4000409585c60022041c2e1001101ee16e800880ef063c002407583160012039c189000901be0c3800480db0614002406b82fe0012034c17d0009019e0a2800080cb02f4002406381760012030c0b90009016605b800480af02cc0024053815e0012028c0ab0009013603d8000809701d4000404580de0012020c06d000900fe0358004807b01a4002403980ce001201bc065000900ce031800480570184002402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5da281cbe10f161ba45cf835c8a0322b413544f58192032c09244f189be08d214ec29d17d1137e33c817689bb0f7c623837489af241c20344b7959e2b4409c41ef97be07bc0ff44ab8682032c25b438b89560e2a266c8c711560d4a262c8cd17c113060b783fa897b02441ff44b7806a067c017447b88f62fa2225ca6914d6049a220cf5b1ee910be7ad8f6e88573ccc7a4418d831a3c72214cf091e390d167848f2286670d14199441f9cd639fa20ece3f1ca90cf671f8e5a836706cc71741c39be2382a0dbcdf11c09068e0d183671e69068e0c6833d1e3d06360c681a3036e070c768418d831a3c2a0d1c41d0346112c74b441d869211047404349865610bc736432b837610ac72b41bb837610a472041bb8366107c71841b38356107470d41ab833206ec7034199836606ac6f9417d82fa35fc0cc83491b2d06ce0be81b30656360211cc329047112d622f82388943402480f449da016407224dd009203912667f18ff6892f3f8c7fa44959f4a0752249cf7b1f2512467be8f90891f3dec7c8448d9ea23da2245cf291e7d121e7958f408907073478a44819d16061a23cce631ced11de7308e768383398c73c41b99c6e392a0b1c1631c4d05f60dc817d1ab506e66ab8d6e836341cc0d4419ba0e641da0c4c1891c1d058e0c481631c21062e0cd8df4831311dc0d881c10372062c0c48dbe88ef066c6fc4467833637da0d4d075035108de83382368473415411c4381a0a20e02194d02d0651117e8158328889f409c0f441d59f6e07520e9cfb503a511367d9844d06623f02226c2591f9d0d9e78d833d831a3c1a0e6ced7039906fe76a81be837b3b4c0de43339d9e06da0c6c1c306660cf4766818d1db90cf619e8eea86670ccc77c41879d3a061a0dace9b036906b674c81ac868b3a540d141c38896070c1a28e9306ce3a8a1a2c3451d61112e73e84419cd210be729842b9c7a10a6716841f9c2e107670181bb835637ba0d9cd95033106ae1a4841d037606cc6db8d93035510766ef8de0869335f4195cd571ad5065e675819683af33a40cb41a983ae06a41959080835306a484441d783ae0d24195907e869306a484343298652410419790368653099482541e983d240fc197903483d3099482441d583aa0cc47e241d584b23f4a0e9c1d306623f0a0e9c2591fa107360e681d3031a3b920e9c33d1de507361998f00837f06fc0e6818d1dc5073619e8ef0837f0ccc77f41bd837a06fc0c68ee0837f0cf477741bd86663bf20dbc1b7037a063476f41bd867a3bb20dbc3331df5061e0c381b706ce3aaa0dbc3451d7106d60ea81b506ce3aa20dac3451d6d06b60e981ad06ce3a9a0d6c3451d69068e0e681a306ce3a920d1c3451d65066e0cd81bf031636ec0db419b9bbe37920ccc199037a06d40d68db88333377c6f14197834607a4194819b032e06641a4414b828206740b7814a84cf050413342eb827e0baa0fcc14103f1106e5f585d718b6174a10aca77042902fe0a380be882717645f543ff87fe2fa2203c143120110160ad8638880703dc5ec4401913a2f8a1fec14305e10fee0a0814a87f30ff45f443f788022fa21fac40317d10fce2038be887e305243d243ef827e01fa078c0f117b10fb60798bd881eb03d45ec40f981f22f621f3c36f17c900be09d802e87cb05542d341eb83d62f7a038c14500e10f8e0a08762850b0a145f043e186ee2f921bac37517c90f7e1b88be487af1f1c5ee43cb8f922f721e4c7c317b90ebe4bc8be487470e8c5f3439987322f9a1d2cb5f17d50e865ab8bea87372d845f5439796b22faa1cac5d117d50e463a38bda871f1d045ed4353913e2f8a0d7c89b17c5010e0218be50cfa2f720c5c1af06a6366c6b48bd91af235fc6b6818b1aa603346aa438d9c261ff470a438b895a04921c4cbdf0fea06521c3cbdf03ee0c8c3fc8138870b2cac1c1cafb19262bca1a4c34919f908e611c905e870308e482e4329865234a20f4c1e91a710df65918afa86f70ce45f34373a0722cb481d436d9e5a0ebc797436b9cca21ec733436983ea11a422c43679d42064c74f43659ce639d47328e671cb23104728435d90ca2f821acc8d111350d5e388889a86a32f940f8c37718160dca0d3c1f117bd06965f08289050906864a1867912e9064e5f188d917b5063e0b082c88307104c5f44179873e2f9a0bbc13b0ce5059e79683bf1e5d058e1a8835702ce05dc0c48dc102f2069c0d081630306063c0c98da11b4635a40d28d531b1e34940698bd8834b34b46a081a51aaa364469b871d17b506966a78d3d1a9a358c6b98d791b0d06860d08d5d0349069e6b481a71ae636240b18da286af377c6f443519bf637aa0d8cddf1bcd06260d8835706a236240c481a71ae90d5e6cf835386a2360c6bc4351831206966b48d70831705f46ac418982fa06846af417d834a0d441a9818903160d240be4353865234aa1a8c1e91a750d265f3834917b633ec3468cf886932f7c67d805b19f10d1675681511d5d0cf6773814d1dd10cce5f38ef5069e3bda198cbdb1f7229347dd432fa05e0b1c818432ba0f6056c83e41a9a106057c84241a78342358c0d481e9031e34fa0d0c1a706560ca40d0432b83d234f2194cd2517b2024c69341ed84fe2f820f4cd3504c234da035cbdf03d201ac0f64325a01a14bc807432397be0b0408787ea8643) (ReplayFast.packedGroup 6 0x4923d3c27b1c891e9613d841c8f473c3c79047999e6e1d1c7af47199ee619b22e3ce830b8d16d611281ae809b16d402687190f2f0db4781479388e210123c7c4290e311e3633c83c884af2fac1e782568ef72f8c41484008ef3055c1fd438787122f7c09c8687070d1da603181368ecf39941558e668ec3051c09c438187021d2a2c0c7070de2160238cc71908551d4638c848c8e9f1c6412e45b58de21c1c2da417d8de205f213dc70704f506e638381b880931c1c0248e371c991d3638d82368e971c6c12847478e323d323a0c7071c691cf63838e328e771c647a7404d8e0e1c643788f1900991ce61118737898a06ba399cb0b15e91cc60488be88a0b1a0c282472d82ae1b52393c0af00ee04da390c0630082192a38dd0611742418a38ccf4317d20f4c7a2471797d629b41d242ab855e0aac09b47079c520894715459d97c2394472e859c844b2f8c419822517c113ee27f8c2d09f51c1631090048e0711d431146fb883e16e216dcbe5026e00ec16d461d860a0f8208dc91f0c3a046c13646f9824e18f420346f382ae052a26bc4d70de3354c0668d548ddf1a4c79242578bd212a412b8c3f08251bb649e8943024d1bae0ae82468a072f8446d85028b97171c1f9ce6f1d0501d603a813680b30ffc02c83f28b8f16842e345b98b42172a0dac5a1036912062d084808b6b16842dc404d8b4216d2025c04b009a07b236bcbeb134e0e82294ce7306ca0dac29446d58bfa09122a8ce13103238520b3cf2d1e5e059c2a846d38d82063a368c14d02711b0e11a85f68d830a3c1448bf485bb3cb416e8f2e8d7f1e241f146bb97d626c41d045a19d221a3c74741898b42062435c8e088313062471046b99c2638547008c391bfd164e2c98be68d6f1d443ab81388107091404182468d6330ec12146ad814e0ffa355c7090e1a049a354c1370c8a023c028c6670cd2014405f46a3948e1a7e170845480b7016c5ed469d8d160a5223cce650556399a0e0c479038239947338e5d1ca23104727417f8e121c340bf469b819a10022d2c5a509311a5e2d284968b8f06b42e345a18312388a24cc5a1093116fe2d08ff28a4b16fc29281cd839a3c5a34ac5bf1e251a4e2df8f108b272cac2c98bde8d1f0b145ec42bd8c360af2225c0d1089515b65958a6d0ad915a62b085688acf0d1c1e68566897b2fa42fe84bc8a0314045f144cd899a2f8a0d0c1a117c9165e2cb8bde8d0b13745f241c388ce070a340c949128e049a33fcb9707350ba65f582e90729169e7d085a68cfb29b45f54673895e12c409240cd819a2f6223dc47b092d19c61dc83bd17e9198e3318be880b7016c3468bde80a3014402982488cdb3e242e8c5a31f3a1742334c05900ca0922333c05700c209222a3c7f90a8d1996417882d024d198e7bf84191f011966010801f02622f6232bc8cd17b50bb65f182ed0ca70d4c6458400877b3cb41de8f2e87733cbc79683b917cd0ef61de8be6856f250415b464f859e4004326cfe51fd90d3e1a78be68c9702a409b46499cb239ba322c28b05ad19061e785ef0bb518fe5f5860d0446106a31ec9a51352049a311c03507cd0d9673a83651c9e3962120c24117b5025604a8be285b72f942b082da807b00f402080f08c4316847f84619905220c430c461f919a0d7230ecac719022b0230dcbe717be013c2c48295008a08f230cc14f17c10b6e5f2833b05b5053e0a7828b0591185e0ab82448c2b24842034613927e15b22ffc2c5048902ee05b80bb17e917ee09381fd124224ec20345f794ba17d65cb8b62821303f408a81088be72e641d045e597ca0c142b083e680df091403782488bbf2f9417f83e084af2fac2f4825680b7016c5f344d782fa35e210dc1f50a2d07fe2f783fe812b1c4410d407b812a01ec0ff444b8896135a23dc47b0929174623d844c88cf14bc23345cb8a4a0cca2e3c525037916fe29281be8b771494241418b8a5e062a0c4c52f031116e60cb852f0a4a06322dac1970a5e14942d8c1a31e9105f6297819702f906e602481b8896b0dcc25a423986e608e22d6c373089d12662ba8498892f15d424b45a788f6074a2d2c47b03ab3e9c0ea45a38aea3f7a2d0c5751fc10c261848be882e705cc1fd435986b22f8a2cfc1750509167613b8e728b33029c09b459783d630d40f9459597b211b401a83ec8b232fa404885fd07f108fe5f48469047d16365f1883117c61616466889a8b03065c29781ab04f606cc1c68e008afb076418983a281f32f6407a8c1501f115e65f18353043a1c3411a457786da3c847818f0c82c702445ec40498a5e37ac02481628aeb3f545398fd6832f065c5ec45258a4a2fa223dcbd908f501260c5818880630124018802e8ae72474203457188d21172023c031008e00ba2b6cb1115fd15a61638af68acf0bf42b1c31507f915760578419026d15461da81368a8f1fd409c45419c26083470a41d7871a38040db417d9ad205f20cbc1d70086065a299cf0d1e4114c670988111c2900de201803707d914be6da81611b6514b67f690008a572c445ee45299c76390a293cb1115e90d361a683470249149676483091d9511ee7d4847b1f55042e4f6810b13c504c66c88d8f025a04c409b45199eee3e3228bc46908a5144e1e481030795143e0c181368a172c445958af68a13115c62884528a0f390c72c45058cee))) (q (q (ReplayFast.packedGroup 6 0x2fa4516c1f511d9289673d85bb143324c40248a15143207047238e3b144a2f8c4a0c8cd12822f72512cd7b144705f44274a1b86020d4250cce5117c2012450bc27708ed28560248e49038117ce53685f2942724c471d80491c8e0702025c04b004e0492508c8ad0ef5222e009888a941f27845ec4a0b86721f12503c223104101665f28be9060a0f3c02c4a058dda149a500c52717c927865ed89e113ff2f944fdc8ed079e2fa24f0c70d0e12278409386ed17d220ac1e7846913f30c2425e49e18e222f9c41c80db019a2fa43e8846917ba24bc0b185c3019a31e42bc88030d1e00dc48349df960a0df2464c57f11912776411813693b710641fc482b81b608c4415484d869618bc42649cb819a0d4a4e1c0430791270604886d4937726c45f547478e8e26de78c842891db2fa423a88ec936b2f8c4d5c6650f8126a60fe8bea931f2f8c41c8358931721fc1488be0930b3c645f3848709161e5c34943b387660ec24c0c5290f6525e649e88de8fff18042f787fe92e3006401086a88df3248437c496d88d2228a243c4871e323c92090c4d7036d047e70487b0823b048408e811f17ed25a62fe882092cf39747394761861a1cca2cfc5510ec101d65858afa80a7164c2c48afa80572f840ba802b0b3e210c029807491d707d4475463d824e0adc31e496597ce07642c788850af901a6034813692af0e9c4ab495d97d620e436b494f97d620ec461461d815224222f8c8ad02c61cb220acb11129d07ce5f2830507c21874487406d97d217c420a83f880d301b403481f28c3f2f84418861e92b32fac536867e8c2f17ac30b417382ae05ca4abc2ff06e9254e5ef86870ff207da4a7c93f11a907ce5ef81a7182607ca4a2cbe3119a250640e88508ec314c43b0854080eb01d40b581368c7b18f446f43a58c0216ac1d247e18606060c1fc457d8afa04da2e8c5d10fc23e2a49cc68f06a517965f283410bc924de0238124926b2fac118831a91cf17f447349338b022f72498c18911fb062c6f5440f91fa2f8a15fc30907f20afc20748f7896623da415c0d11055222e115888a91bf297c46f48dd915a2372497c80917c524b65f583a5193a0e5a493c4ad11210e461c88bda924b194c5f1491b900a2f8a3eec7dd17d5143e2878f7e8533033c06d8beb172e0a6248cc01d0032150248bc023003e1502487c2c711a900ce1d18033073123ae4758be8918b23145f54431927e2f94223843117b223b2483c90717d101d60d3802b00e924265f3821918260e8a483c5ef044624065f4809107fe0fd403780a700a123fe5ec8037117523f65ee8111100a19e411a48f9824e1bb435584de91ef18c430686408a1f3e04331850e863f2f6c344870d063d23b65f48305097923ae17c83fe8e4f08fc01b872704851ab635683f491cf023c12341a597d217bc1e783fe830b2f8411181a48057069c015818491ab235457b48e394c61cca427c84f17b918765f285610c3923864fc8a0117ed237e4838614881f103c5fa4613965629b430941f9907207e246ec68f02c6091201ec03d009e094a1d8c3b10d8117ee4d385fa80b3016405548d982920ac245fc8bf17d523566528af48a53390c2ce8e5f0a51234e34782250801233e13089e8911f0e2c44748c987760f92445c00d03c602241f745419c2638545ee838d17be150444545f397d620c42f945e597ca11942f248c590620e82461cbeb134e0c6a36bcbeb172e1b5a460c3cf0d7522fe3068216917b058435848bb904201422fcc55f0c520b0c2fc48b982ae0b2245bc295013a0e6233fcbeb0cfd22c63a7848e915314547fc48a587560d421dbc645076e1b02451c4f508a5227e26b81d68d631a3c358489597c2199430f40518c8a014409b44e589d213941644891843e1bca1c8c39118f20e3a447c12505de1bca445c205026d221602782948d631ac42ff4881812e216243ecbf50d820ae4124485d960a2bfa42cc19f102121561f1826702c213f2429c8ad0bfd2146456821c909f075c6f5484d890a1152425c09b014605e2028c08b00a1211e34783ec908b248c0bc484397c218340ba81ec8b3f2f84306859e9067390c32485c683af070c3d881d70e7920ae0fe861490470574164807709f92086145880a90230674092480b82ba0b22255c055095520264148807915a20162008c790439200e5f08b9f0fa5200633481368fff2fac4188b990e2d1e4e0b3814705b917e62fc87928ea31d440d84641844619023f4c6951e49090608682408fcb05f40db47e39e761d023f0cf6b085d1f7e2f7809104911f7625185eb0c7d1f6e0668739844a1ce2292c4810a4916ee24085ba8ea31d340cd473b8e761d423ecc73b1ec91d0639d8f62831306243a0473d9c3e1cf2361c9a70d851f5e2c28be28f831f045f147038e062f92225c0cf0895186611286188acf12942b347d5905a29843c482668e4f019439347d38f12187a3e1cd911b1e1f0c09847d1879e11a4284461f97c21ba430f47c5879e1f123e7cf6b1ee51f3633983948f8f09ec19e47479e721d1a3e2c46508b1161635585848b731ef42dc47c3829a1ada3e0c8cd06ad1efe2df90048f7b1e9420f47bb9e0a2f945f38f1906da1e3a3dcc6570f6b03340d741a597c20b340d247b39d0e06d2325c0450c951ec670e873c8bbf0e9c2ef47ad9e6e1d1a3d4c2270456) (ReplayFast.packedGroup 6 0x1ba41c8493b85a21bea49bc91b12762352368c5310aa21b42165ca6505950d361a6893693bb008c01083f692f3038407482dc92af006400d83f68da31b442a048d9922e1f0a460cbdd1bd614c41ad482b8e8e3d7a3f4cbe506721eb61d683ba8e831eb43ec404b8976012a356c7e90d59105e7bf84171f010afe78682be8e4f040407f82f280b312a45f2856106820162390c7a70f8d01a61a580688daf24bc5f542bf8d2a0afa35dc561058e2bd22dccbe11ca209dc2dc42578c62095a356c7e30aee1d02354c2770b95058e0cf8bdf02c6187e04a8bda82c7009c0128be917b2058c234884683ff02440ff461d915a1ac22aec021003e006434788ad00a22f6229fc6590a8112f67868a5288971afc0934433897a2fa202ccbe517d217a42328058868b3c3c1a2442d97c620a4280440392ae2f9216ec2dd17ca0db45f343f782ce2f9a10dc0c904350fa65f2813703b20eee236806286b71f943d241a79efe143c1f4828b0dd502f641d8839017a060e3768a6d011102f65ed8183058e226444b8579135a05fc418882917b22f9423680bd17c208945f381a7067218045f485df17ba191416982c9006a055c51642d18b3e1e9215fc741053b3c64790418382fe226444b8579135a2f640c181a6842b01ec45d41a793c219fa0c1cbe502fe2f9c418882917c2225c57a834f17b211b405e82250c02069c5a2860117ca05fc418882917c2226444b857915ea044c1a789ad17b211b405e80cd044a08544e18363031e1914136818317d202441fc42158c022f9c5ec8be508da03e410a835b074e19140c7851308da2fa404883f904da2364390421597ca11b434241a797ca2fa42ef8645031e270c16840bd819a2f6405e8be5007611b407c804106f61a1205ec83b10721bb45ed817f0113149c5ee407b97ca0e9c50d406b97be23441c34069869e0ce4500406380761a12022cbe9047a17f42168215008a064c30e853f0a9e15542a48c550c5218bc3188063011201a42168631008a2f8c0318be9172e29b462a816311262f6435d86d708d2230422c8a7a80d32f6c0c98be317be2fa463c88cd12360aec5f0883b0dda2a0c0348c57079a0f44447822517be2f9c09d8055046a22dc0358295105609d435480bd00f60afa034cbe3123620ec15d86ed044a2f9c5ef8be9034e01a41238055116e1912034cbe3123620ec15d86ed044a2f7c5f481a70982091c14682bd0516016c034423d925e2f6a0d3cb1102c20f245ec867908d208d40b4c29d105502260c98be317ce2f7c5f48b9714da08f40d3805b00aa2f6c0b68c790c3e05a40b781f500d2058c4498bd905320c6c35889af02c20f8c47c406997d22f8c48d82bb10761bb447c8143105626b4490844b04ea049418484fb011215741fb4063885a2f8c10a8045032618745f38555086610e42108bdb18f223345f086ad17d21a3c0b183bb17b20fd420186b100c601a2356cbe917c62c4448d82bb044a20ec3768bd901220fd41ff80a706121914415818f0f1a08d230ecbdf17ce155462a804f0c3608f421c8421007e00e407c4045885a2f8c5f3821517be15542a48b1118aa1ab441c883b10621bb45f0872715022a0c30e804f03de011414a843308420ffa30ec42d18aa15545f182150d5a20a44188be115062a0458885490a9e14fc41d88390dda1c9c1128bdf12f22fa462a868f02c601bc5ec86a908d20eec1fc8433013e18724bccbe306a603344188be1105220e41128be9162225e45f18be917b61aac5ec827508d21f824bcc645048e05841e48bd90cf2010c2348235046203e41fc897900c62772541cbe902c52a062fe8be88e4f2f8c5f48309105621542fe82350cf220c45f0822517ce2f7c5f488dd0e4e058402783d7041a07ba393c83117c220a4112868f02c6225c03784f10e4e1aa242ac57917b51c9e02d884a8d5b10b45f18be9172e29b431886bb05321ab41d287b5043a06bc34788ad02c62f6423483f5006e100c5ed80630d5604dc401815d0d6108565cb842d17c614fc2a78a6d0c6215b449e8943046a24d435d83a5042a07e43c3885517d205843938a7f91a22f6a393c7b5043a2f64347816308d21c9a460cbe30cad12f623484bc885b2f6c4978a6d16222bd44a182a1142223045ed8421086610b45cb8be9162229b415083a517b2024425e83f5014e29fc48d8be917b202441fa868f0d6200dc201806302ba04da53fcbe117c629f640187d6946b37ac52648c1885a2e5c5f48a6d16222bd44a1834f054228d45ec846908b22304508c23517c510b65f48a6d16222bd44a182a1088610b45f18235019a1a6c508816317b21ee453dcbe114d72fa425e85fd05fa1ac40ab84f48d5b18c45f58a6d074a0eee5f48bd902c611a435643b187620eec32243b78f6626121d8c3b1076d29a64c583f094cf393c3d24a5797c6283c52ac831035d291652287b10e7a1ae43f24a37837228da3a0cf3d0e811f6679e87d88e773cf439d46958d2a3c9a349c693090d294e3498f268b8f39c42e34a519262391a527c1891c8d2936499841c948b05f40e1402b80562f7a3f0c7e117d125c600f89708be31a3c2f84173843e05ca2efc5df17c928fe53180748be717cc5f54a1194222f8a415c0cf105524e606689389277209c41286ec91bf24ec4d288de946f07044c08524946b2c4449f8af49467)) (q (ReplayFast.packedGroup 6 0x2faa4d3c2a117d525b601e8aec927300f456747d9807a1f62483c03d15c5240601e8af891ef00f454548df91c62faa45fc03d04ad10b62168bea808b01145f540bd817a2faa309c61317d5224e51f8bea83f307e45f54881807a22fa400c5fb17d50ba601e82e88c3318645f547318b1a2faa37cc57917d51b0e13a8bea8c8308c45f5463d94ea2faa30dcb4517d5179641d8bea8b33298c5f5459796d22faa2b8c03d042d10f653b8bea881f20e45f5403d97c600f45f08bdb119a295a01ecbdb0e8e088c5ec8be908d20f3c2f7809117ba00f43478900807b0b645f2803d06ab2f8c58882a112362d4c553823485b32f644fd427380de20020d2cbe901222c5a01ec1a517b600f4120cbe10b1906965078be282372c641fa40478226278a01ecbdd17d2046c5ec804717d218c401e83cf00b2069208dcbe717c62f7c47b8b97079e2f64234803d008e2974507863106961f4422d8bdb05c22344598835312a610b449c811b044617bc3ef88dd02c224d436f8240834b2f645f483cf0e8e03142f78223124e215c16c84f309ea0494164825f11150166007801106aa25b201ecbd9007a11a45f4403d97b22fa45ed8a4717c62f745078747012217bc1e783f5018a00f44d38b97008e09cc5ec8be9079e03141848bdb134e2f8c0238a5d141e10c430a840f17b22f6c5f18a0f034a23445ee8be706962f640648047161610f43a38be9012217bc1e783f5018a029c1118be3141e064c02c8be70b1200cc440861a80b3241c3228ab701be063c02c85e4881f2f7c46881a484e709cc3478353057609e446f82b70c7a141458d84df081e0ac439a89e884f32f644ff427397d202442f7822302d106963a38be9079e024437c8352807b2f9c1a5874704462f8c5ec8047141e031c068883b0d8606bc5f486010e620f3c0d28bdb11a22f7c55b8273163e10f401e427397d2024455b816980de166202ccbdd046a224c3c6404780b22f8c5078bdd008e1d1c2f582230aba2f64146818f0042006445d808b16220aec55b83c9107619e43768be9046a11a41e78168808f18c45978b3317ce1d1c5ec85eb140e249c2fc822309520d2c5f48641079e0244302860b018a215c18184f5026e15c4027804708fe049443e888b041609cc13c859696671d1c2f5822317b62f645f18a0f11a20d4c5f4868f08d20f3c048890192021be401b4b2f965e2f6c5f18a0f17be0d644c7883b0dda15b45ee4241848227a2598cb5506b12cbe5ec8be5162a11b42f58a07153a2f9a47bc8f717d12cb611a8bea9173087c45c4b2597c62c863888bda808f032c0234b1f97d211a44834b19814e07fa58bc59903fd29a64d38bea8b8f1d1c71d8d791446141c2e388c08cd338ec534459987ea00dc334859894d31e6449d8b1284232f845cf8211112924d625b854702721e0453448c597d62e6c46248bd97c61ffa3a3c74717b11ffe5ed8bd910621d1c46681af0ffe29b40488831141e1c343848299126a246c1d988bd100528965f28f0506da2894245485797d20bf4219404786aa067c02340c597d211a40ff40b381820314059474797c6215a3a0c7a30e821e5c3a34b1597c62c544ff89b197d620a44d8831a962b23b45f24b138f4620ac3cb879895cf2f942b588a4816702cc5fa4a358fc628d2569cf6b0a1e1c6251ac73b0f321e3c57348c19af237ac3f288c111b335e45ed87a511b228d2419cdeb03162f7428c8ad31efe3e04331853314061b44419493b93ba25e4580893a960f0b3c7f246a98e421aa453385c6960327744ab876695a71e3c5694afd92ca3fe2576c5a715d92be65658af18fba3fe2576c5a515952b9e23d85a715cd2a4625a8a7b1ff22a1c11d8a9095972b2c57644b58f7e128425a87510702193e529864f151920ae1a2882a95db3f945714ae78e0a2a0c5484ae394f62a1c3ec8ae30ea12a4625a8a5315212b8e5168ae194a62a3411d8ff90a5908e63a087990e761e3c11c4ad39eae1e6239dcf6b0e7508e623d85a704712b3e2d385d115971efc25087d90ea228b4544c2cf14a508e63828a830472294c544421b801a086a546d01b151908e680c823894a7406454646959e1e1a523ecd02114a512d681084b48e771cec249474f8e9e124a3a3c7470fb12ade347840095172a2c5f543b38cca0eca54eca9d05b52a865508bea9563208c5ec4aaf8ce22a52555cbeb14c60e8208bc119022e09b2554ca5b14352a9e4a18af48ba311042e8478f8f9e29aa026cdeb17ba3c0c5f2804d0f1e2a9648b8aa38a621e4a22ec1f508ca1172550c83b135e0e8254fce3b17c2394413b853f0df52176591885c8d3b164c34e4a9d97ca158419d8301074e0f8254bc2970709239e14688e6952b16e43c74a9187021d42546d0210b5920ce08f8832951717a43e6453f8f4a14fc51a4a89945a1d42543c4a115062a1611d8ff894f73fb453d4a838c42127253dc621200d29ae7bc8f8e89273ddc2494a658372070225ad04d09690e06826838094a7413c25a4239a09e08e2516d04f07011be660f8a6a88971be409343b3852e112a10dc013043507fe0ff8be887630ecc1d843bb87762f9212bc25717d505ce25381728d5b1ab45f34857945a1c5e5f58829172e1c5c5ed8857123528b64ff8be917b62f744568b11128a2f844978257126d286e5958afa94031d3c24849e197b6) (ReplayFast.packedGroup 6 0x3c144fd87e906da38ec527831b0be608945f08e510b3a069c13b8f191cf628943d988b10dde11ec3f185190b4e28dc3368f730f3214cc2e5889f0a0d04265ee8be9079e048c0a0810882472fa41e78bdd1622269c1e88a3f017a049409d8b2d0635042633e81fb1542281205ecbd917d20f3442b404b97b22f6c0668bdd00961cc43a38be117c6032c5f485fd012211a427a82ef028217c40ab872d029e1a6c47380df0bca02f4182833911da076416984350d0a0de44d386ed0ad22cb434e88f8817b2f745f2867d1409012e5ee8bd917c62f6c06580c9019a2fa42fe809108d20f3c17587db0ce6215c1fa88f709ea10e4313862d089217c40ab892506a62f844688bdf0e8e13044b489c105920c8409b80df01ae0ec4027807103960a52015c10900962f645f48747012200ac5ee846902462f845f180bd17b6246c35884f307fe26ec18d412397d200ac45e410997c600ac02586010b322f7449680bd91be103c2f286ec80972f640158be5009626ec476404b8056012c5ef8bd917d21d1c0488be508ea2f8c0ff8f9517ba237c1a78e7b17ce0db478c8a251e0a38ec5078e010b3237ac7ab88c517c239442ce82770f661bbc3f180bd019635e452287e50a0e172c299873b0f321e3c2d385a5150207cc08484b512d223b41828a330b223fe421a88b900ca2592084cf570ba21eec2dc8919122e2b4a05ecbe90bfa02f45f38be50e8e00ac2cc8be3118a2f845f48bd917ba237c1a782150212012c5ef874717ca2f8c0158bd917d207fc2cc88c517c202f410a8be706da3d5c7828f191cf6283c2ce87b30dde1f8c7288e3b1c0209dc7b58833144a1d3c7ca85a70b4a2f7446f834f1616014c6f5868f05862adc16c8bdb00562f8c05e8bd9156e2f745f4809117ca11d43478353076e186c2cb88df02762cb4089889302461664266826d13be238418283f8876f166433f42d99af2291428385cb0a661e647b982d9090a11fc1db8be517b2106417f89c315ce1b4a1dbc7ad17b21d1c5f286450592055c51942d99f2a1d1c5ec83690c32094c28782d90cda008457e84b485b32f6432288b882130b6400e810885b32f8c4628be117ce1d1c048806f12e20fa2129cbe7075a221210acbe917b211d404888d304a502f60158be3017a0c6a0f9c21f03e507fe5ee88df023a288405e81fb1555042604885fd0daa13b410a40c58e220472015c02b00972f74023cb0b155100ae025802b17d21d1c2f78bd901222f8c23483cf05d60fd402382ed006e09cc2da8656808f2f645f480c508d20f3c023804b00562f745f18bdb0e1a1c243b0834f08b20b843ea8b9f0dd208440848202818b012c0628bdd030b2c2c46a411b97d217bc04883f502361da2023cbdd161623540258047018b25244a3804d936a2f6a023cbe917b201345f2847517ba2f8c3a3802b17ce088c02585ef0122282c1e78bdb05c2296c374873302d21a3c176891b0e1a20b443086650212011a026cbe917ba2f8c3a3802b0446012c2f78bd901222c2c1658469079e296c553866517b6246c347816880972fa45ee8bdf0e8e2f840158f1917ce09dc507859d1ca217bc71d8a2d1c0237ac5ec8f571cf61ecc292898505d6296c399804b1f2a1f44313862d1ed635e452287e50a0e172c356874f05b23c0c29986690f1e3dcc2d385a5009a1d1c5ec82eb17c238ec7ab8be90c1a05d40c289010cda174433184170a822aba026cff912da24e43368663140e15041fb8a94809724fc13c402b97ce2f74585802b08622352015ce7b141e1d1c71d8deb17b235e45228be9079e012c0158ff91e320edc026885709e901363a38f95019a01345ec8be901220bb430b404d9ad2283c3a38e3b1bd635e452285290f6638043f28bd905d62fa42f78f5717c239444ae8277029e171c34a87a30fb21d04098873b0f1e25b42e882d90099012e5ec8be9044e0f3c06282fd09e900ae5f48bd90056089c2b384f480572f645f4846917d20f3c5ef858f019a2fa42f78bd90122046c0ff868f05da0d4c5f08193110218340ba802b0972012a0ffc74717b207fc5f480910bde13cc122403d97ba3d5c2998381007a27744ab893b0c8a393a21ec52b11a90e067ab882b068a1e3c39d85a7070110665ec8be508ea100c5f343818d2e0e02175cbe9012217bc1e784690235094e5f4821f0b2a07ce47582ee82c70bbc0b4411d97ba1d1c5ec8be9012211a433e894f087a1a0442e8be700d229a44628be112b21804461822503f620840f98b11082a184c57f8bdf0b262ca44938a57023a2f7c5f48469087a2f9c09d816300aa112c59681ef061227e42c8843704a62f6c32584190d8504760fa885713f22f6c44784f51002068452384cd05d6047446741f397b22fa42348be70cfa01a453488c517c22564300894f087a1a043a38be5146a07cc47683050d760e9c2228437088e1c0c32288b908b9295e2558a32946b1fa45f342398c622f6410d863117b20f3c2f7805905d105a60b483fe809b01345f3403d946a00f411c41a5834a2f6251bc907152125763a38a9e917b22f45f540c5818a2f6225ac4b5007a2b2a21ec43d12b90a6631e82988e831d045f347d996262f9a1dbc529146e0eda1c0c70509361f6452983810ea128fe1ee89ba945b1d1c5094a0f8e8e27fe71d8a5093f72c545ec4381870200f451647ff8ffe)))) (q (q (ReplayFast.packedGroup 6 0x7fe37f800683f31bf400341f58dee001a0f9c6f5000d069e3628002834b1af400141818d6a000a0b9c6af000d05a6353800682c71a94003414f8d42001a09ec66f0005048e3358002800b001c3308004823b001c32f80048237001c32e8004822f001c32d80048003000c32a80008213000c3288000818b190c00440c38c760022060c637001102f62cd800881770cb400240b9864e001205ac2e5001102ce16f80088163060400240ad827a000203ec0b5000901e6058800480db02b4002406780fa000202fc0790001017602f8004808b0174002402d805a0002014c0290001005e0008017000500560008015000500ae5f38be317ba2fa405e8bd908d22f6c0228bdf11a200ac1a5806d0172050403385f113960d4c08482290e1a1aac36f80c50166080c06140b997b207e45ed804517be01b423488d109ea02442fe810901762f640fc8bdb008a2f7c2fe809111a2030405c814f02c2187410e40c197b201b427a8109008a2f7c5ed870d005602cc23488d106961aac06280c11242042c061c5550d4502ee1a9868f108e00940fa816280db2f640228bdf017613d4036846917b6234404885fd022e2f640fc85fd012202ec0368bdb008a2f7c08480c302361aac30e8161029d046e5ed804517be02ec03688d10186046a08bc35303f22f640d3868f006e16d445d4109834a2f6a061cbd903f202440228bdf005613d45ed88d10696036c08480c11406051c11f81f5006205a409b822512d102ee0fc804517be2f6c468802b028212b40b9821f0be21de41a9816d0e1a1c2435580bb01662484047cb2b157901b60228bdf17b6234403681f917b2050423480910bfa087c3f085f102121aac1a9406d97b62f641818469012217f421987e1024607d4084813b018501165ec811d03f21d1c015834b0b122f6c5f48469124e17e405e84f5109a045c09183d103ea21641a68055008a15640368117011d01b610a81f917b22fa44b485fd012211a4322813709ca1644036840d10f9011608b8045011f089409181f2808b07e45ec874700562f8c05e8be9022e0f4442c834b124e13d40fa805502760d3409185fd012211a45ed858912d2011410a8645026e091c267808f0212030e06181f2808b07e40158bdd017a2fa408b83d110b20d2c49381ff17ca16240228556822f04745ec81f900562f745f48927017a13d40ff8be50696011428b40c183f204745ec8bdf00560d2c04880c1001a004c11083d107de0da45ed826105c22f8c18f8116818307e45ee8be304722f8c09d80c517b6030411281f284730bbc09285f106a62f6c114c70d022f0314060c1f917b202cc2fe809108d208a40a6891f022e23fc136868f13fa0d4c2c886ab0e120c1406085730dda2f92114cbdf17ba2cac035421597b202cc2fe809108d20c0c3f0859104da02a4422411d823a2f8a0fccbe117d22f8c0fc41ff97b2295a08ec11d1649023e5f4808f13b502ce05981fa823b02cc08e41f981661ffa0f9c0b30635069e059842c808b02cc02241a581661b5a0b4c0b30531053e05981f8824702cc4dd411b81661be2084c0b30d8503160598640818702cc59640c1816618f205dc0b3135102e620780b3805602cc45f8be881671d1c5f0863117c62f645f48469079e17bc0488bdb119a02e40658059164a16d405940b997d20f3c5ec80b910ae1ea205ccbe117d22f9c1a58bd90e8e02442f783cf08d218c411c82e9164a0324059c2ed02d100ae5f380b304f200ac5ed80c517c502ce015803d927e10f2015c12300562f7c01e82250446012e2818bda807b00ac5ef8bdd17d22f8c5ec810911da2f9458880bd009611a42fe809111aa046c34788ad02d100ae0918bdd17d22f8c05e804b17b211a408485090c5a189c4768be5012217f4015812317c62f6408488ed17ca02f411282230f522f8409d8bdb119a06bc384843d127a0842015c0b90056214c700811b0a1500ae5ec802b021223b478181231cf637ac0c587471c76293c53285bb17d210cc18185fd012211a41fa80bd00961424313862d01720c842a0811f0a521ecc34982c90186020c5ee8be310a62f9458883091f2a3f947ab81210d520afc25e80c10ae202cc01e8479140e2ac40a78be11c9e02ec33d87270f4a0bcc37d8105020e0e041d78ff911520d3c2c782e313c1053e71d8bd9005623b47818be90bfa3f947ab814908f2281c1588e4f1f021e9450086fb08f620ac3c785a71ed61c64483403d80562fa45ec8469017a012c08480910bfa0fd45ee88ed17ca2c4428481230c4e1d1c31680b901063e542198f031cf638ec1648deb0316293c53285bb06060c842a0811f0a521ecc34981210d523d5c15f84bd018215c405980c3026e013c01e8ff91152143446a8229069e02ec134403d97b200ac08488ed1e06048c73d8deb031638ec527811f0a521ecc09086a9097a3d5c15f8a650b761a4c7ca8fe51e3200f208dcbe312862f6c46883530e122a5a059c325016623541a78458818300ac7f284a309863c647fc900d007902e63a38bdd17d22f644768be5162202442fe846907ea10cc0b0815d09d2133c2708571034a030434782b90792010c07c811b017200fc4648bf482472f6408488ed17ca2f7405e804b17d211a4022850882132f8c5f48f6b147e0f3c01585fd17b23e547f28deb03162f747ab810917ca) (q (ReplayFast.packedGroup 6 0x2c145878bf6905731ec179480d96561a32400d00520311ffe3d0844f046e1e443cc82510351147628e8bf48ff7058c0b9838e8fe321dc09c46ad8d5a32341d747ef8cf20f5a086cbdb0dd227a4172810d0df11fb636789d88deb19e409346d78dea31d436b45bb823210c436785ba8fd717bc1ca47e78dca1bda2bdc57b0aad1f8e3438755020a1b5a36ec6dd17c11d4e1408c2f0505129e0bb8126826b1e0c3a94133826a04cc5fa44a5894e129409241f583ea085437c47e194be298409346dd8dba21dc2d2c5a519061d223ecc12505de052a36cc6d90d8d1f2e5858afe8f930b3416a8bf48f772fac2f5822707291eb617e83fc8edf064c0d74763897612e4092475f8e121bda183c307122a2f923aeca2f139d1b365f1885084cb404413246c99fd2400a34ccfe91ff91a5e7ed8faf0d910d9e7c28f98866339ac742432f837639520ccc1991c090966198832f04b23f72198c3311fd50cbe0f186c90ec63ec20f1c1e30ebe3e6a0f1c1e30eba3e1a0f1c1a30d9a3dc20d1c1a306ce3d720d1c1a3065e3d2a005c13f0026078c005463597c61a5c5ee463397c62344386889a8b2f29840a087870ede165a2f6cbb50d310c7631a831c856b18cc15a4329865217b222fc45f0bd91e5619487948f43117c3ca479fa016407a3cecf7d1f251e6e7958f3e830f3a340c341a9a0e206a23ccd07120ed17b682b85ec8f2b41542f646afa0a61aba3c8d0510d5d07a681481e884cb40941324769a0460992198cfd904b31d8c12c8fad06623ef212cc2591f951d8e7cb875f9f061d767b686cd9eb20d9e7a3832f9e620d9a132c265207a0cbc819426584ca411a364c6c906623efa364c2591f99192e0218bd886ef3eac2378fa885e3050c5f2837702f6192c17840b181622f82354c4690d511b1e09f86c90d8d198e09f86cd0d8d19465ef87f50cc501fe09f808500fd0d5e5f188d106ad191e3288bea8b33050c17d84a505e1057e0af85988c7318c457b43f587ea2f722c3c58702be1214317864682b711ac0ad85650c5218e23aac7eb17bd175e2eb8bea8b9f173c5f5475390da2f823a7c86917c11d264358be08e8f219c5f0474582a223c23a1c7ef17bd1d063e58bdc82b305645d8473f91422f8a050c26117aa0282359c1450d651cee0a98a588e6325f45f2472d92f62f9224fc153093d03ee07d8bd8866b053419a419182920642140c28117c10a0e1418be085cf0544173472792e62f9238cc97517c91c060ad8bbe8dff2d6c5f546fd82be2f1a37dcb5d17d51be63a28bda8def04fc36346f58e922f6a377c73f17b51b5e3a18bda8dab057c32346c597d62e6441886548d870c5c23d46bd88e628bc22a46b597ba0bcc08886b1903210c2020c041026d17b62f6905e8d5f17b482e46ad92ee2f92126c249185a0932354c46d08e62f9448989d68d4f3dfc4fb8f8086e3291c5ed436f97ca0dbc05183708d4b2f7c46886870fe11a860a681368d3b114460f845a8d2f22b444e445788ae313c2284695860a17f427b469393e627bc5fb40f797b203ec60580f68a172f84374850a891312245ed86918dd21cfa2cdc59b17d51a365ef878b058119be5ef8b2b097919b634681788c27267c4cd81268bdb184c82d85ed20b1184e3098bea8cd7083409b4669828e04da331c7810fd9198651d865f94722fda2ecc5ed168e176232dc143067e196a32ecb0f15e9196e17d82f084ff05b4130886304fd19565f58b5719322d7a143c28717c117562ea8bea8ca32dbc52e8b608c97027409b46438ab615945fa46418a42148c09b42d793a6323c4ea41f397b61d0c0f9873e816309fc14180b105ad03ce45a8bd908ea0244079463d858a227231dca09141a04e231bcbe10b9a16f413f461d9eaa26f230dc81710262fda30cc81510362fda309d05920b62dd2307c7731525174e25485548ba327b463b89ea8b9714d45fa41958b1206522e3d00d201e2b7456f81388b7704e448689d68b73291c25a45a78bd6174a2d2c86f17c1162e251858a8b37176461e85ce8b332e4c46b8bc6873f2f9c2c4839e8b2f20943b145918bde17522c5cbeb0c1a15522b8cb9f0ae115ce3fb87fb17ed15c63c588648ad320dc41a81268acf1e14093431992460c62086c10d027115565f582230bd6175a1cecbe70432312c1ce452590622faa287c4f709fe01cc290813685cb278c17289e88a172f845cd886489cb20344098430897b2f7c3c387e68427050410944b593d632444f4447b972e26544f144658c1e2e945f0443193e210c222eca3114562fda225c46d08a611261ec83db024910ce5c6891f15ae2afa08cc11913a610c64fa8138885b2f7c57287ea88332e145b985d6882f264c4cb8126881f2f841438c31050504664e7811913a50ffe5eb869086332f5418c43f988ca114a0cacbdf0b1606521fac7f50ee21f221e8c7530eaa2fda005c08700fd00260058bcf00110f360058bcd00110ede0058bcb00110e060058bc900110d365e1800a865b2ebc00543279682002a190cb3f00150c2659d800a85d72cdc00542e9966a002a003c92b000d0b964948006800723ec00142df91ea000a16cc8f300050b4e477800a857f23a400542b191ca002a14cc7a1000d09e63cf800684d31e74003423f8f36001a11cc795000d08a63c88006843f1d7c001421d8eba000a10ac701000d) (ReplayFast.packedGroup 6 0xdce7fc85bf200a0dcc3cf8fed092a3f941679018950305d428d4a7582ba148c27e497b84ee39ba2f3c51312f60f2a202c5e708090fb640e83ec94d3236c3c5887094cb405480b82cf1fca1a62054d00d201e2b7c0544a6196de17da52cc74118de0f2a52bc8ab11662fda51bc667134d03ae07380eb07cd1b8621888e50dc212d2519c28b0495190e3448642913b3fb444e4a3191962f8a06ec0dd01b20dd2516c5930a7a2bea054d00d0152403a512c6310a2f0f3c28b43b5876a2f9a510c6e90ae1283e37488ce8fff2f7445687fe8ba7174c5f549e594c608d45b1405d93c632544f2403f80ba00fc0f54a0d9eee40147c689db0c4111be2378be4941726b41014a09930a280e3538f8894032cac4fec5470fe525de5ef8b2b058125765ee87f50ee60f2a4a5c9230731023e3c5808e91cb10c409c891f13d91a2e345839888d711ac5fa464397be236c3464575945e2674514452f92922bd228fc60116de18fa24cc97f0cf22f7224bcf2d1e5e0db44c68be4889b2f9432188e486ef24fc4a541e386ee12620eac1d5093106f60ea8496835b06b40de41cd889a3e147cf41978aea147c0cb852f03c506fe0df851f0399168e0df8f1289b306fc788444d889a168a0e9cfa303a5135626a84d912b9219e06889768ebf24f443346cb904e1b2c3af400b801a002a1c7c0db071d029e0538be485f312e417c40a98a7202a2356c6ad17c9205640a8e1486bb0d745f049fb8ade15ac5fa49f996e61bea4f0c829072d1bfe5f58995172e1bfa4edcfa103a5276620b8127022627b24e9ca7314da0e52191cbdf16560c8a4e7c9970dca12d24dec99517d5001e003813892ef033c4c9892112ed26ee46f83e0903f2e04380438f8002042440f838e8e33192c38c49a986ee125a4c1cbe3119625244c149a797b2022c07b499f91be0b8a4cdcf89130b168c7ce844c930719940d746199c26186470a420f9c26083c70a47538ea62f824bec20905cd252e5f2894b07c2237c5f346b19c26385429886b092f70a6409c493b84c21ba449d4977861a242c203436786ce15d24aacf2f06da25545f249759e0a258c781497394e22bca4b6cb2b14e22bea4aec64100fb091403e824a929f2f84727836b0c9124ee05f828d17c11dfe5ef87f50efe1d0a2b8cbe1119e08e408643d58ae22f8217cc3d505f20cdc2b148b58abe22d249ccb970c8d226e44d886902710b1616280948b97403480783250b95222673288891ccd17d60fe85f4925715845f240a98a6e04dc56e80a89253013c09b49279f1a40647d0900503a6188238ac7150e26049a3aec09101261d7248acaad08f5241e33185fe8127024c5ec490190522dcc5b141f190622e645b140a9828a04e2053c0a7015207c247dcbe5060a02aa47bc15709ed23d64a48947046922a601d813687db0fb45f146cd923e279a1f6c8cb0d990f4e23483d30a11015e1f6805701e915ee2ac857a8fff2f743bb8b0b07911a5e2f5877086e70dcc454449586e61ffa22fc37308bd0dde1bb84948aeb15d41bb869684cb0dcc132476986e61da212cc52f0aea0ddc0cb851f04b2400a226c37708990cce28f8332837b147c0de43498a5e065c1a48e84837f147c0df44838a3e120a0d1c1970a3e14bc0d18f6e831b065c297851f03190cbe2978197065d0cae2978197065516c60cb852f0a3e16c20ccc1970a5e0662479c1970a5e0d2473f41b38a5e065c0d941ab8a5e065c0d541bb8a5e065c0dd8e5a8f430dcc3d0432986e60ca23cac3730f2907a61b981e883a70ddc0e941d586ee0752478cbe30c6623440938709035d22365ec846d006d22264468889027123be46f849f17e923b64e88c8d13a523ae4d089a3024d1bfe5b786fe91d32f743a08c7d05e513765f2803509b90abe73282af1ccd0d0e5f283ad00760dd219fc33f06860492473c6e113cd23961ef88df87520eac5fa46838d0619d40bb48159c2620545ee444f9e6e3ce41b68f03085109461b9900711421e7c3ca844f046f08dc3c8825111bd0d763a38c8506b921964168be286ef0ddc4328be491bf41e40d848d38d12137a387c1270e1e1a240bb4007800e2b12385c70b0e1e049a406c80d17bd0e3e09382970f12084a077c101020a0e3a076c0ef01da1bba467c6f9029e1bba398cbe513062c0c39848c997ba2c6c462c77707910c865918321158d001e0038abc917f17742ed46ff94ba1bfa428c8510e6122f637488708ee318342ed43f597ba1fd43b883f518de1d02040c099010122d62ac8bf491632e6c37489e29153401c3cf87ff1143406480d823b1ff2400244fc903080d227680090149137399443f8e6691273cdc299488f886209b425a891f0dbe04e2441c13b02492206040812490f32f7c3c08ac505321d0a43bc9f50dbe27a2439c88302710c2e1838bd1061521be04582a50499217642e8bde90db20ac1eb485797be1a343c5885690d717ac2ed486794f2219a434ce651106399a391c7230e7518ee7bf863b1f0108e63a4823906b907fe4eb81ff139d219e482840690cb3ea451e8faa8a3f3b241838eca8a3b147c28e486392262a4a430c76507c521763c58b2b0d1a215e0808742862f21cc18b485198de1cb209acbe110ea04d241bc3e3024d082e10583e4862f21e45fb408181020fba0b4c31707f903fe0b480ff071d20d621889e89067))) (q (q (ReplayFast.packedGroup 6 0x1a2434647f194be2d123a6c81d0fe2216a0d4c74d03511ade6c886b71b1d16463f58c630b212f4619f845296973cec5a84591879e1642099cd910266363a301c60316952f3e2208a0892f738ec721833d12f52d9e7bc8f8c962f198439d48f39c760cac5628b1311e51d5663989d48bc327d44f543c58c06178420d43c18d820f141e042a5854a0a8c46f45638d0e1d520dfc3d90ac5061e0c381be890312040df4483830e120a3ccc48109051d363a68798891b2c5c2464b59962e3d925a8cb171ec506d674481b4959f2b3c5f545858b0a2f8a558cb6717c51c3e340870e8e971d2c5f54a9196b22f8a516cb5117d526865488bde9307251c4c1494d869e2532493c2c714590fb61f68be28ebf26843af43ff80b60ffa334c669124d107e55889268667107c1994bcd852e2c6256ccbe1105e1b9c46583d4910f1a4c4438ad902b12f2e11580850489195e32b873e95ab02142ff42d795aa403a134c77d05ae09a41f148bd973e1e2445e4bc98bd60e525e3cf8d17810c4618883fc978b233446748f391e60cca584cb0920191ca639488d70e4a1a4c25a48a7903a229a334c66915610f061e0864487f326147c487ce86930f3c1fc41ad869206b23e6c5eb0f992f0e7b087ce97833dac7bb4bbf97ce076409b831104312ef65238b6c8d9b2e7c3f884310d99200624d880096331bb45a2812686e73dcc7c683728b7300142dc441f865e09dc20f47bd8d120b023a5cb6b073506c62d681b0811f2e7c4908a6f011d1b8e5f08b9f0dd2236c3c5835c8d5f3ce458c46698cd239ba0d8c32903371da43a686af03361d2c0d846dd895e13d22c2c81d0b091b2e37186ca8d430a5c1c141358dba04d409c466986d6394229cc7bd06650a7e806900f0b8e14e429b8668853739947338889053e0a6c3504b89a00a09443cf8fed1fca0b3c5c44acf8ce62b3a5ddc6730cb52ee67828be517ce3c641b68b46976f40140e98620976b3c845d7497b924e25ea27dc2c709f52ece3b1863e97632bdc6508af2975f3cdc58c4bad811607625cccbeb173215a432a46db8db61b1a1e0c3c10d812eae0db827a866b0e9c19a4b099612403a1b9c9db1f120dca24acf3b091e2c5c4d48f6309363ddc24a4373930a0dca24bcf2d1e5e125c4c48bf695db2bb45f54ba98ed22be6357874a85032be41404ba7883a2b125d2c9851e1a3e247908ba39ee62bf679b8b191ebd113e2278b18929f1d9c0a6889a924f39144a74495924e12524a7ce4f129e396457e4b959ee6266a5c8ce8303592e3e09b81d906692e2e13d8e451cb12e2680c8b878b5a08da5c2c2c715f5169e5398a6d0b4d2e065b2839a88d72f9419c846b11be0dd24ddcbe5067226ea5bfc669096d224e4498b18800f21e4003480190021252584c5370a7204da3bac91316121dd24bec97d07ad2dde36f84b496eb0b0c23e840491ef17ac47b4b6d945e24fc5144b6997022dec5fb4b678d562d625b0c12716bf1b943654b398d0e1cac3978b3896bb1aac5adc6ed16892d664688359190e0d4a5abc88f10ee04741c3418d831a16c42158796920329b45cb890096a318145a5c5e10bad1dd63ba8a92968f10a42154b45920a1852563c5e7158d16e608b84310dbe16e25a1c9f511d92d065f2846d07cd24464888a9293c32fac5b989e0967f11b422a487b9cca21ec73342138f0e084a59ec61b101e04e248ecb8b0735227e48e889e96770b84523869c967310c425a4b37923e09b24e6c9131399239e4fa88e6966b2e345fb462388da188a3e5ca5b0f95224e78c8be717ca3c141b6889296671b041424a61932a2982227cf1917ce3c3c790844e8dfb292c37e4b3185120a1a597c16904d92cb63448126963f291c514414f829e04143aa47eb97d60f3c3f54adf932a24843af48bf8c0a22fa56acad515b62fda44ecf8911391e463748b9f00b9056e2f1815a8e373fe48008a648e0f1e443a545dd97d6177430285d68de318045c184f68b4318045b784f686e71c6c1b9419795be1bc4383819684a31c6c12844958e36125212ccadf0e0e1bc42d0825888572b7c21543498de21c1c1a4448d95be123212ecadf04b9068e56f86f10e0e16840d1418d8de21c1c0c6432f8de21c1c197432b8de21c1c19541998de20662479c6f10e0e23ca0d9c6f10e0e06ca0d5c6f1035506ee38386f103752c6656f8f4c962f2b7c7a7441397d6104c61f8394962b1e0456882d6937711ac4dd47f190ea1fc22d8c70715be1bc478c85b0846f1c6c3ca8236962709dc7274b039556140257ece711c761072198c33103592be60b682c095db29b43624ae597d62dc44f04ae39612298c57a4adf9e8626647a24ad79cbe0d92569cb1115f521ee43d829f17c12b3e5f585e9079e0e52556cbeb155a173a565c8d10af10de623a8378958b107c19944ff860a17a427f489d83d2261444e437980760de2561ce650536399a3adce3b04ee390c32447599b22363c3ad875917ed2ade5f3858906960e62558ce451cb225ea557c4d91e492ab663085d4955720944138126854b076415288de953f024c04889d085af2b0c6488ac483f307e416b4a97833a067c2244a9588fe118c22a44b397d612cc31f446b88c211aa1f9c3f3035b16840d641978b42065a199c5a10665061e2d08186831b16840c645b18b4216c2548c8d10ea90e2e1c585610aad) (ReplayFast.packedGroup 6 0x494042884b0b1a311c41182d502ea11b443f828510a20a3432282db028a00ec4b08963111e211c088428581462fac2ac86110b1a0c044ca8b970eaa0c1c30a8235050a0a34322888d05b600ec49184df108e15d402e493994da0e6a442c6070a2a267a428cb970ea60a141308a0a850b0934428828490ff16340ba8085172e16243038515111a093443f868f14160d4c1308193050d21fe042824d10fe0ae4161809911be221409b488d8b120a3432281d9110b013c0bc487f849a0a1c428c68f032615e2425c63d049a223432248118ea6203e1478645054a22123eccaef15d20f2c2f385131592043c447475b851a0b6a166c2cd1661197e51d865e873f248c1cf45758e6a15e215bc711148e0ada153c9ef086219ec15342b7856e15d23aacbeb105227e23a7c98517463e223a4cbe517d6265458c81a10dda1c3457f84cd16462ca433046cb89ea1162348c9c513d1198e5f58995127106865f28beb132a2c440d0831b15be08d232fcb6b0e0118463088bda8c371d6c5c8461197ca2c440518beb0c222e5c1838beb107220ec5f286ed132a29b45e6839b15fe1d2c38681a116ca2c8c59484cd0cbd184605184e997d613a216ac61105aa161a2cdc67b102e0f5a2acc0a317d62f8441884e9932a0c6a1aec2e10ae10c7611d901486331a4c136430f85c212d20acc5130796239414c8279101e1a4c0ac8bf6861716ec2188754855b105c5b042ab90a22f92154c2ad055204da051c0a317b50a9e30d82f284d31d1c3a78c8b17c1090e092822184c2081e115807e8147028c5ec41718d0228a2051c2070b1208841a58631095217ac1348be50b360f6c1ec83dd152e155c58884e90ab2162425482210c620d2c2cd8a970aae13a41ed83d907ba09a45f2820701461f64348813b0d960e3c5e640a38b1208841a586310bd609a45f2859b152e12a41ec855709d2081c46680a3173e1ba446683dd07b2089411382230e92200c22484f5027601540188bcd10961c24365866305561cfc347824281472e7c3748b1107ba0f3c05184a90bd6106c2c4863106962a5c2ab855f0af60f640b88515078a182422484f500aa2a5455b8bf505c20a9c55d89e281471df417080a306160c3c18e8319156e013c02a84490ef205b43a3835d102115665f082230de6174c3ec860b09ea04ec02a802f152a192c2ac88ad16be0f243b58bcc90230aac164477d973e1ba446689e30e5a20b440e877d0592223c3c1887f0e8d1cb63748b9f13c6233411c88030efa1b82153c74706ba0a9c164459b8bd612a4110834b0c62081c2cd869d08260e5423282e117c2089446686e904721d2402e8803123e2484396480b81fe03bc1eb47cb8cca1f5a3becbe50cf61fec46786ad02261aaa396c6ab119e07d60fa8138844312a4388820713221df446685eb0e5a18c41a58589095608842da83db07291df64c8872d17c2088c3188207095617ac3798a5e8e5b2fa45f246ef80b61bba348c2230ba6098c34846fb93c609b44fb893a8d2317ac27482c88cd718345404649915a2aac20040a38136028c17145af9c8619245c845658aca2dd21f8c1550d250e2e466869082e3067411381710ef10d863be8860840f081c5ec422185f60e2c40842078952081c5f284ab069618c42c4822107b62a5c1c5422186c2081c5f2846d069618c45ed8711095626542c485eb188e0bec1808557033a163427a812517c2088403f886b0132097c16d890110150d861a58589040e2f94134c6310952311c2ab819f033a0bec5ff4207840e26545f48bda840f081c5f0883115be2f6c12acbe114f9081e10385c9152e16bc2de85cd07b20d2c31885890aae26542bd855f09d2052c48084f505922a5414786c10f92161a103c63106962654183869d05c22f6c12a8be1173620c437488cd047221dc17285710272033433d87fb0a120d8451e872d15d21c9a100c201040e04da12ac2230c6212a434b834b0c62265434e8bdb05c22e5c43b84a9044611fc242858904aa26545ed82e1172e21dc1838b6f14ba298458d883b1072183c3e58a5d17b6265457786fa84ab17ac4358b1112022b7c536855904d229b456f8901162217ac5cb887704460c1c5958b2315de2ca412a8b4d16ca201452b89ef147227b44f489cf156625fc472886116321aac26f8735035d09565cb8877060e2d8c41c82350d56137c33c8683099a016c472814902221a3c459869313da2a7c4918ab3153609342ff817904aa0a34148825b02c2028c0f5866b07e109a60af8aff128608d45b1880516d62d944558269028a19ec40b83d702c2063c58b84fc84d323941348b190d56273c4e287e6962f02ec3224817902e186c08281070d262c5a5ffc4f5089525fe33d898712fd15662af855909d21b0416447cb8dda1f2a307c8e5096e183a37dcadf16321aac34143978df6329c1cb4bfd9cde06d25fdc9430d41212639f88490b492fe65398af285470a8c0c847d397c22e7c4a186ed0cca1f4c5ed4bf189ae2fc22d2c5a517c12fce79d848c865f23cc197836b15892fc60e187b097df125c0a886708c87190c5ef4bed8dd227a25dac16710de19c21a3cbe71e320db45da41bf868e06fa5f4c7111779173e11288290b9d2f5e5c18b438d9e2d0a5eacf8903a51ef65ef88d10f792f4e2d18f2494bf112420947ed93ea1fb2346cbdf1196)) (q (ReplayFast.packedGroup 6 0x1a3c43e87c9111e0394173867b0c290a1e17088b6850b0c4c28d415b8bd612a431883dd132a105c209880280ff18c402f8757152e1a3c4568bd917b61a7424285eb02b618c45ed8a970bd601fc143863117b60a14386870903f90a1e39c89d280ff12a43188b1117b2017c3ab88ad17b62a5c14289950bd61a74242847f05c222ac459868f033a067c12a807f095218c45ec805f17b62a5c14289950d3a0b840ce819f019a1c343848b970bea203c12189bf0d5618c45ec8a97019a1424239819f033a112c5ed8c7909522c4402f8757115a0a144ca85eb0d3a0b843478b97088a0d8444782231042051433d80510e4e1fec13082070fe101fe0d787390b1a235c5cb886b17c22d8c43b877116ca090c408859b05aa0d8417484f510b202143f7807e82b72f942b0828702b61d523f7c25f04910ba61fe81690d860ba4372810f0fde049a408c5eb095205840c784f705120e5a407c4b513da09840b4820710b11fc6188885884ab09543adc8ad0eaf20145ed4255961609523aacbe506a20a94164824d02ba2eb212acbdb0c62201453085eb0952162412a87110e720e543a6ca970e5909565ec868f0bd612a42c482850aae13b4298856117c22f9437482550e12265c39c890684ab0a1412a8be08e5b26442ab8be9125514c62f584a90a610a162f584a9152e1cb41ca841302860a1439c474990422f942b08351075a0e9c0284531846e104a12ac5890952155c2768bd90bd61f5429886ed0bae219c05182548e5b12a40cf8a9708f51c7e46688a6821b291c086465f90ee27a417289f313de2cf434940d581aa23ba312c11313d5186e12e848e8ab7156c45245658c4a159230ccb2714ad0a961d383ad0549066e80a819a8bcf23342f342438286080c27a82428c2b20641eb42878c62089c3ed82868c2318c427a8286821b233c086460f81321d4a303c8b30cbd179e41781ae8aeb1c245ae455993ee09b2298c2250fae264c49e87f0879714c42a88138838b22b43bb83ca82532f8411180990ea6182c3028bf50f920ae41668129038a0b9a286cad517b10a9615482a489971b3c3a644c392460b8a24ccd911b1e1c7c38e8757111e080c24c44ad8ff20f5a24cc3610d550a9e4f982a688f71ea45e44229973e239a0acc87704da0ba44f989ef054e08a40ac42db850e142416d8be4888b1cb45f04397917e22d2190c9130c1d0b6e354891313e627c415387730bce2a4a16ac431166e04e2143c34b0956112a0a5c16102950a1640186aa84df1de409242378b120d2c54b85570abe15ec1ec85eb1122088c2aa8a2d0c16112427a8055005e2a5432586c10f9222d443e818f01c625f202fc34b00bd082e5f5882916e60e5a0edcbe516222fac5368749172e2e020b6cb970ca904be322812f0d81028e13782630591017e5ec86110ab2028c5f589950b122e5c3aa8301188e0bec02f8a73095a132c26184cf0caa089441082c9051a19140ec820b0a19017e5ed86110146156417d8c4706022fac4ca8b970eaa11b425582ef0de613d4092813f010a017c3888a47099a16344258839056e1384126868f06a6064c46b816d05aa05d45f5858d132a2e5c3aa8085049a2144347887f06a620840c98601081e0e6c130891482db29b4523866317d62e5c4ca8589073618045b5882308f601fc1438445086e05b42ab82e903b6252a02fc0a317d626545cb89390ab218440518beb132a2e5c3aa866306020bec25582ef0de613d409280851f2a017c142858d08da3f941b6904d0b1218045b58b6505b60b845218a4b08aa18a43178619101e08da16dc0a30ab218443318c4717d626545cb875505f612ac177860110460c0437984f5024a02147ca805f050a212c5a48b6516d620e42c684cd027e11b47f2836d209a0c1c43b8347046e0a34322888d05b600ec491884704da0d4c4f789b91622235c5fb8b1912860c8424c450d8b1208941648645009e1434042824505860894410828d03b20a3c14a847f090a21f2286c4ab02491386145875a846f39447fc8e7b060a3d5413b8e3b0d4e3dac12682c90d1e37ac2708353031640344688e011c121ec430d8236868f14c42a888e485d309b45608abd05d21a4a11bc18b0312391c72e8e73037211dc3d981870b461e6c12e848f1352126c78c8f251af23cec0be8b51036e3ddc13d8f8d083a276c56286211e1e40141a390191ebe08dc7b9889c88f7098404c847b03b204dc0278844850b2fac4ca8b970eaa04fc3318c4706020c1c38681fd073619543008897046a208c30a892104ea27d44f8828508da0a3432282db028a25844b1811108610a160c78aef15d22b1a02fc0a317d626545cb89390ab20b540ba80a317d626545cb86110eaa12ac17d82ef0de6049404284f508da0c042c48601050a15640518beb132a2e5c30887550cc60bec25582ef05aa0c0462388230de6049409f84f508da0c1c2c4870d03fa1b1432a8897046a185402f866305aa021423685890c0e145428684fd02c215d417083a308aa0eac1d4862910f915d65f5827513e227d44908b97132a1f6202fc57505c2115422c862900be20422bac46d172e265450582610ea60a3432282db028a25844b18111111d0a162c6884b16920a14170845508b218a402f82cd110a2042142c5590c22028c5f58995172e1d54331830105f612ac17786f309ea) (ReplayFast.packedGroup 6 0xbc5ec87110e121c340668beb132a2e5c03f839b046a09d44df89b90a9e2cfc0d0409980aa29cc0178bd90e121c3462f8beb00be0b844ca807f1072225c11a809906fe15d41a84099805e2fac4ca8a7312422e5c1cd8275137e101c4dc89f1044a1b145f08601104221dc62f805f0ebe06841a883a7111a063c3ec405597b600bc5f5805f0e1a1c245ec80e5016208944188839046a2f8447581fd025222440a18beb0b122f942b0846d09560d442ab812504ea0e9c314862f010a2e5c4fb84e1049a0e6c075860101320152094c83911d62f32087c09313a903965ec87090e1a00bc5f5805f01ca2f942b0846d06a205ec1d380b1044a20c441c823517c223ac0a1864510b2021412680eb0cc607f45cb8275073627dc30080ab0133026405f40e5805e2fac058870d107223ac3848bcc81631c24386802f00ff2fac0fe816c805f00bc5ec405583b20a94375402f97b6162408780e5021e02c403f82250952162431883db07b2155c163856117ca00bc456881d104a209c5f08151027619e4092814b079100be2c484a9016218c42ab856117ca157c163857b021e0f641ed83dd00fe08942f5802f1122049427a813b152a090c11b85550bba3054305887c805f17ac2c484a9016218c42ab856117ca043c1ec83db07ba01fc1128be1119a20c4432882f08361bb42328129005e016c02a84df04ca0492017c2b70ca62f840178be1095217ac03f8225105e162405886310aae158443282c7021e0f641ed83dd05c22f845f281510efa04ec0ac402f915622cc09484a90bd601fc1128831083611944178589016218c42ab856117ca219437682c7021e0f641ed83dd057a292c0f7866504ca241409284f500aa00bc35e8718857b1ba446686ef13c6248c55b42b78dd2162414a82e10dde0e7c4f14243907220ec5a98a1116b507be5f2867909be1a2c3568923131a0c620acc157024904a6254807f105e162405886310aae15845f28865021e0f743868bcc821f02c42548589021e18c4396410f80fe043c40e8be1095204a44138825115a02c411285890c6215ec2ab869d117e0b1c2b0855f08fe2fd45f286ed02a21c3433c84df05e6016c344820903dd054620b8bcc821f02c4254858902a2043c0ac807e82a32f942b086310aad043e2f580b100fe089425485890c6215ec2ab83950d3a0b1c2b0855f169a20c45aa883910762d4c23f848517ca2f843768607117e0e5c57f887d02a22c8c594809301221a4c47640b1952e2f6c121805f00fe043c0588809044a09562548631179104a640e8be10c56182c2e740b18e222f942b08351074e0eb41d4855b044a12a42f5856504aa1a3c60a82ed01d60d4c5f081930c8a20840ec81291322291c42c8169057a1bec1308465016109565f285650bd6158411284a90eaa1d243158be110620e52121ca9700fe043c0ac8bda833b264458f41598bd608942548631072a20e441d82b6821f0674254805f0c622a5c34e815900fe043c3188a97095208945ed8809179105665f285610c22196c1bf8350821f043c254863116222a5c34e848508fe0b845ed819d033e01fc112805f0bd621ac1ca8465169a20c45aa883910762d4c303887717c21dc412186ab0af2049c26688d70cf205641e48169102213d416d410f895218c45888a970d3a121423f82e117b606740cf807f044a017c34788ad0bd621ac1ca8465169a20c45aa883910762d4c43b8be10ee2208412181270cf2095427a8169062201440a282d5064220441eb810f05322b0212ac631152e01fc25482250bd60e545aa883b1072067c0ce886b08ca1a741708243024e19e45a98b1100be112c40789ef13e61bb457f86ad05d6095203fc07f17b10af61fe81690d8601742328b9f042e088c5f042878822102203fc07f17b509960a08bcc84ab2ca452b415b94ee0f8a03fc07f0e22162407286350c6217ac254807f0e221ce41ca89950c7a017c3e08be117d21d22072c63109521d3203fcbd917b6201c0728589095218c403f85570ac22f942af82c70af617ac31e873902b60f741ec826510421dbc29886f3035e0d6426686070b7a2e5c2c6844909ea235c2c3805500622a5401780510d82192c010818f0ea60f5c12a82bc84cb039439b425584c20b8432f415b81ca1ce4318863d0bd61624254807f0aae15845f2855f058e15ec12a805f0d3a0e5443589d305c211fc24289950c0e2e5c56f8b63088a21dc5b2860d0d821bcc40881af099a093446b8093010a166c3f382d506c20ba44418b1881cb201c384870d052e01fc066870d0c62056c2f58a251eaa35a43848c790b1212a42ab85611e062f941638deb1f2a09547f280e5179a0d840a088030892088c410827700aa00c43c98e7b100a1a3c11b80510b7a2e5c010814d09323c64584826502ea135414242659ff20a1c5cb8877068e35e43538f6b0316062426b81d71c9238ec7218e5f06ca1ecc26c8f251e762d447bb8f8d13b61884802901900920704241879b04ba123c4d4849d0b0225ec5c88f0d1e422ebc7af8f731f1226147f69001202a07a4194875115f2099434c8367085e10ac2148ac511e610747008e510f162ce450040e580be01fc066870d0c622a540ad85eb0e12162425485570ac22f942af82c70af6095434e850905c212142228bcd06c2088c2098805117e20441cb86c1172e))))) (q (q (q (ReplayFast.packedGroup 6 0x11143188a6d17ba277c2d585c5027e2b4c3768b2910721d5c4ca88ab0a1a1a4c0b089e71566056a03bc07705910af67f28fed114216b419482bd0ea11cb63db8bdc8e532f6c3558bc48e4f2e0c4e64271932609c2391c6e9148e278a357cbdb0d122344317450b8d5e26da262c09100dd08b6562804d923215444a7401797b62f8c5ec80170e120344063804d0b8a17341a7869d05c21b944d782230989005e0268225069e2f8c00b850b17c617142e6822517b211b422988a30f7208b45f0450b97ca1bb45ed822317c223343c4850a802f2f8c00b8011009a17141a78bd917b61c8c1e686ec8e472f943ed844a879b08941118802876f2f6c43c87e3027101364a3894904462f840264381810a0fbc1308390801300241e683b707021fdc52b87448e37058427c471997ba2c6c3c646fd9e322f9c243848b0f2e136237ccbdf1bfe0e3408f46f396221bb446a827a8de3139c2778b408bab05b4284441d8baa319410b42e785ce1072375c05b05291b663fa827b03ed18a63148f7e8daf17ac25185d68d8b1e1444a46c393aa0c1c37846bd8c4e18b45fa449589b2122c792825d09291ab65958b848d2f115c5f2436f867e03d623688a2808303d41b7804085031d4c140468b94da0e12338cb970cd326545b1465f97c62344135465b9322275a32bcbe3119a1cfa076c0cf17b6236c3878a4701d9194e3768ae28c9b10c45bb81388c932f840ba884303da2e841d0410d97b62334374810c85cb1ba452382e484732f8446686e9047118f65688a5b15810bd617a83108c6b2c545ef416797ce3c640b3848a8c5f1b5c5ed462b973a235c59486fc8abf157c5f5462991c23e0230acb2b162918460ae8a32873f2f9c19c839e8c1f2cac5794607858e158457d455b935e1f9a262c4c50ab5180e7f2862085ef0bdc18845e781c204740748b9f05a917664ca89990a1d084e4128a710425034e6c787c301a601ba2e7c4ed1fc905de4a481768b432f7445688c88b3321ec2cc459b82ae005c3d485eb00f916661b5888917c2051456181368b2329bc232458784460b2215bc6e9173e0ada2c0c581129223522c0c29715f515d65ed86e9148e233438886f88ae329b450d456988aa015e17087908083015c02086848abf298c2af456597ba151c436455f96e224b225fc4bf0891156e5f08569173615c22abcbdf16560e22036c06d0ea5153e02186848a631a3c1e440ed8dd203b2291cba1173e174c5f0451b805e2f72173c4d705cd017e53a8c4700bd143e5e48bea89e3038400286b717b513a613b886917c1129e0938689094d138649e87d2854f0a9c5ee42bf857e1ca226fc813102d06de00a81b6846f042411b431984461a5a0d9c31917b103ae0d980ea88f711ec5f544d58f9a2faa261c991177912e6066865689572e0c3ba415b9072056a0ddc34b03750b361668be08933179c5f1438b87162f6a239c59117d511be3018bea878b0f145f5446593262d12228c99512010c861908be2866f0d3c4a54315866e0c52222cb1d0c0d10ae170894a837f12e40df4429932e2d7a0ebc1d717b9057e5248b2902bd101e5318ae487fb11942ec43e38a8e07da1e3c64917c5074e50181d287872de45be8bf68783164c57d439f83b224221cbc92707450dfe5cb89ec86cb2b2c5f1433183262152195c99117d1092e11186c104950c861a98c87035d0c765858bdc863313d42ca812484a341342df86630c9a094218ac3150b310c5e5f08317103a1692175c7cf1f1d0ba65f382e105c6304c10c42e79bfe2f7c5ee8deb071a2eaa16dc9e90986279a0d1c1a306ce1a9a16bc1370602143a075c0eb17210af657c81b10d920c743b442b7948e080a149c03b0c8909ee0178be684cb0a2c14683c107860f1c09b424382ce0a4c33842378f0e20da0d8cff91fde400438d901b036108163fe820517bd0836066845084170c1420441ef947a11ba0ddc34f06722b8c5f240eb89ae119c70487b11c8a06ec33480ea83b71b6409c41b797c20bbc322860e835b0b5c80641a19f122eda0b6c47317b105665238bec8297083417941299c762f847288277174d03ae26b84671c121ec40db827b12f638ec19581ad16260cc2072c67b11d102c623c87c280ab08e441a402f869600bc5f5805501332654105405f82ba148c27c405597b62f6402a802f17d6017c04c8a7318be1b145f080e5005e2fac5cb80b081cb2f941a88b4108da0eb41d3864b09c226545cb80eb074102c60178beb013229cc32a80550b1226541cd8b6b16ca265441d883916222b7c37684cd15fe13c45918b2900b619845fb8693148609b425a80e5108902660178beb172e00bc5768be101322f9402f846d0ac20d441d384e11682192c0bd8055016203ae1128beb132a1334536874b073618045b2882100a2063c347835307921d0446b8ae9160a20cc3498a4304ea197c11a873502ed02660178beb172e026402a80b1005e2fac41d8839132a1624266805f14da04a43768b110e960e6c33c8aff02ee2d942d08b231652016c0b083d70d2619845fb826d1486211432f80e593121c8a058c02f09d102660178beb172e026402a802f17d613344ca883b10720b1c30385610b1229b409486ed03b60e6c33c8aff02ee1ab44df8b6516462ca402d826d17ee26244224099805e2fac536865480ab2f6c04c805514e6) (q (ReplayFast.packedGroup 6 0x28240c0c5bf171105ce0e488b680a72c445368af512860a845f1823515f60df42b88bdf172e19541d285c50b4629b44a18be3046a19c45b28b29172e19540808401115619845ec816314ae1a3c0d78451132a11141a78be71622014c19b8a6d172e1954080867116ca26542228b2900b62f6c521826d02e6156c0c0869082e705cc55988610de50cde19b8995172e2f8c22288b705c21cdc1bf8bdb0e4a21141da873a866f22ec19b8995172e2f8c170873706fe2f6c3928845077e1cea19bc33704da2f6a2d1cbe117b62f8c5cc850d919a14322cdc6df0bc1164658d886283e32dbc4ca81f08afb2e0c4e842f197ba2c6c17841c5838a2f72293c7b30df913f60c4859c85e319e4178433586020cd227cc4fd188e13e2286cbe30202295226fcbe11ca209dc26cce5917f9135e0be8e090e7a1be46f687e4883b2f746f5838d17e10af60dc82bc859b10740c481c10b3a0b321dbc3b717bd12f679e8b50894f3cf45ac448d9e7a1232243cf3b16b1120e2d1848688cf168c793446589b2121a22bc4d91e4d06d673881b4889f39c45c8441f92623922024c931009106260c48e48883b0624024433d92660cf2203c9331c89070e26b81c286532c6c19443ef8afa2f9a1f2c8750d990f365818be287371aac25341b7803206da11bc0db046d0e4636b8bea8633128c18c4387915a14321c0c40717d50dae20e8bea86c3003c2cd433f927a1642155cbdb09ae213c73d84d708ce06241558940861719ec4b7896b06150ca63bb84b712262e0c54942ab942a0aaa178cbdd115a231215ec1c105790aae24082ab0f650b363d98480857b260424042ab9c921672153cbe11ca2285a0bec17d08cd096673d8799143108f65f08e4f06d6259a118c6e9173e29a2106c687140107f630085eb0735075e19c834b038f10545f241b18c161b020cdca5917b904060048bd8800f2f7c25e87870e860404003400997ce00245ed870d18f2146c5ef81b1046a2f744a9819a83632f740048be717b6146c5ef89950e121c340fe8c79172e254c0cd86ab06c2223c397866e833731e45cb827508621b64395872f1415058e45988ab0d2504a61708a1f08da0d0422a40fd896223da004c00917b5005e5f283050e0500265cb80cd0e1a1c443848c7901fa049c118892104ea058c5f2846d17ce0ce411e871102c62f94236870d01fa08c438481271ad231e400b8b97019a0ce45ee8deb045e0b84505871d17ca24842368339045e0b844588d791b222f845058261090a09d40a18f6b04ee09645f082771e322f941b68f0509ae119c0c4804903ae39240e0859d0906122c7288d791b2224cc20f81b509b23c9479d848d08da0ce4117847f090a08347ca862b044e05bc166819b0a1216dc313875303da39ec49786c1054a0a441478129172238ec2bf844f17722d645e08f610f3a3dcc7c789db03aa39ec1138d910d4e27cc4f786b11f1226142df81b1034638042b88009106506c68108fef200e1e7c0d8877913f614740e383e484b3049412c8be517c2088c19c846d0b6e189c3a982a509b909660cd8452847b08bc170810b17be2cac4f8838717b9066e78c8be506da3c1426b8467031201240eb8e4903821674241848b1ca224cc20f81b509b23c9479d848d1f2a40841e78f550d4e11443588b511cf6123c71d8f7702522e447c6844f1772276c5e1842f140607541b389851fde16fc803879f057a0b3c58590190ae216b4700832904b2066a117c4590b861152106c5c10b92114a0b1c70d0e12054407ec0fd002e2e5c0668be508da050419f8839100629b44ca8451079a19c43008b6b1042246c3478a37041a2f942368141067e18ac3038c4717ce2f7459181d911561374349844902c60492106c041006a1124092867305f60bc20b1c673165d03f6536838316462f7453688390ce22dac5b289950c562e5c1b080fd02e6290c0b1417390ee239433d83d109be1acc4c3816394ae246a07ecb970e5e1cac39b4017972e03340068013027e08f44ca8b2107b6058c1a780fd08961a740fe8be505c208341178017041a2c841ed823d02c60d3c34e82e1027e03f40fe899510722f6c63c872b02e5005e00b8bda845f054464986a117b620e41be8b290e562d8c4f184b516d62acc3498bdd10c222ac153420d97b6004c0068b21047a03340b1834f08962f945cb80fd07b61a74170820d18f2005c09f81fd044220e44ca8173896a2f9c0b98bdc802f2c841ed823d02c60d3c34e82e1019a2e5c3558a0b010a098400b83ee82e700bc0b9420d827e07f41ed899502a2138464986a117b620e4117837d16520e045b18b6516d60f445ee8361111d058e0b1870d17b505ce1b089530861058e09f81fd16420f6c4ca823d172e0334103826117ba058c505846505c21a5a0b1c235024e17d41b0820d096a2f9c4dc89bf0862142423682ab02c605cc1c8420d819a0b8422b820d17ca149c1a58be6861f001408b86e0847b2f7411e863114da2f744ef85c3172e03341038261061e149c579865d17ca2ca45f3846d06721cdc1708a1f08b11cde4ca8a0b13d227cc4f7869317b6295c4638578861f2f742e180cd040e09845cb8737132a289c1a785c3019a11b439c845913e60c3a39cc995144e0d3c3188a6d13be170c5cb80cd08da1164170820313d227bc5ed8c790c56295c2bc473797ca) (ReplayFast.packedGroup 6 0x24da06ac25d0921018e29c8bdd1616296c03188d50a5e289c4a383c680c714e452d8bdd0ffe2c2c0e288ad0eee144c25b8b8300c6035446a812317b62014555890b15260a6454c843104e1018e29c8a5b17ce2f7403a8b2905a6296c5ee8b0b115a1ddc289806301b90b4e52d8bdd161612dc45687770a26037411184511706071419f871912260ca42c88aab13ea1b3c1938acd10b60b4c33087ed0e4e0f4c065846a81bb2e0c3bb88ad17c220745cf84cb01ba08e45ed455f8d561c7a1f3c9c307cd14e65ee827a89970384265434986f60d22102cbeb079e081229bc67707350a9e02482a689df040c14942d185a22b12273c78113f9132627384c9083513ae46f868489c70424067858489b72c3c46a44d98d56195a268c5eb09a20b5a26bc5eb00bd13462f58a74897b399c4c58e6485bb045c08d82dc896f2fac414855e8387070c5ed449582ca1462239c4f5010104b6096857488d72b3c06487d088af207425c4445945e196a1fac37b11450efe48c8b08876b142c7af42939ca20a4c5f043ad8f0621c21d2c5ed12a22532166c4fd059a1ecc24a434d869a2cd21cbcbaf094d0e4e27a87d087032f4c16f41659e1a05921bfce59004f3fe47aa8fe51ed62abc5a58f771f1a009c4ed8baf0c423c844008f0d201a403c1f9853715ba16621b9c893004d0a4e3d3829286b7390c26c431d885205420b2c46702c908de301900483f72ecc5f5419f8ed608da020c5fd041500b65ef87f90d49009e7aa86a71ebe0dca012c19f17be2f8c53f81fb06b62f8411185eb063a009c012802d164a2f845f2856106420d4c5ec88210d1e01021adcbe316422f8c5ee819f17be232c0168025004e07ec18e8bd907da17ac5f2856109520bb42da8823008311b4020434397c2394413b853882f705ec5f1431d97c60cac5ed42ef8bd622ea16fcb4b0aee12f214ec2770b5d0a4e72c828b84ee0fca072cbdd163625742a380e5027107ee0cf8bdf0c3e2f8c5ee8027004a00b409d868f115a230c5f5883117c208d441c883b044a2fac0fd828b17d624142fd428b97ca15845f289b317b229e40fe846d0c220102135c95305a909465f18711152101b62238f9480c30184036423d847a38ec294424f9e1a115a102c5e9082507c65f587a908e507b6066826a83d72f7445683f482db05b422a41dd969e246a0e1c8cd141d06ee14e848c8323045437c8dec8307049425281570d2905fe1c6835a801320ec41c818300122f6a022cdff09ad002644c88970af226b40bf8831105238ec47e8a4f0b3a06e41538e7b0f66061c782846517b22c845f28e5117c240845cb800917ce24840228f1906da2abc5f98be506da3e5413b8e3b0d4e191c7f28deb022a390c72c83f31126121c24889a903223d544e3826c832309dc08a8e431cb20fcc44986a71f2a3d7c7bc8f8d13b609441fc4165897a0a72022c0090cfd00e601c804503d5058e7aa89c8822b070c3d8873d0d720482081ce010fc90356318807480c7058c081813b17ca11b40318339022a0f9c27986f101aa0b245ee88ad02ca264c555875682cb2f94236833907ce0c1437884f305920c1c5c18a5b17ba2c2c3bb88ad1526144c56884b708621b3c2be410397ca11b40318339022a0f9c17d84d109e6138c18386f101aa040c17782c9170605941648085049e0b0c15c845117d605bc20d4165824a05944568bdc82cb0b241d683a714b62f745858777038a144c549816516fd05be302860b11bd045608a85eb0cc504565f2864b0ffe0c7423680630672035408183ad074e04540b0815d07921a3c0288163844a088c37f411597ca192c3ff846d00c60ce406a85870cc5040e5f2835107be137427784f305f6192c17787ff059103565f2828b051a07641a883df06020a4a031cbe508da132427384ed09d615bc2b58a5b02060454164828f0512198c031841b0c1606c41328be706720d0c235847f02c6191412280e701a9058e5f2856f04ca0a24147856b08da0ce41a1846b08fe191407180d5893e027c1cb406382062f9433184ed09ce15842648bdd022a0b24144828d051e208452d8b0b0ad615bc27584db08da2bec2b8810116de26540f8859316462ca45f381bb0e662f7c1a181d90c8a1a1426e8b970ce2018c41c883b0d022f6c0c88449098205bc06a816304da0b6c422826103ba18da06ac3530326192c5ef899508da16f4224816f03da098416d89f70d6a0cd40f5839308aa1b5406a41918bb61a7423f81b0822b296c112822317d62dbc496410397ba22b40c88103022a05ee080877a822b088c5f5410397061324273817b1052106c5f2856114b62f745858ba10ffe071408187770e66048c555811512420b7c5ed826d15262b44218419197d60e044ca417b97ba1d6a0b2c20502ca064206ec139096e2442031ca6317ca0ce423680630ac2030427384ed09d615ac41082c917ba0c74147828d0512238c0ec868501ba0ce4236868f01be270c3b68a8f0cfe17dc1d286bc81bb2dbc122867f0bee0374316824b10720e92031cbe5067211b41bf882102f60c0427982c9051a018c322417b86fe2f9419c846d02f62d041a88bdd074e22ec322868f031e2c2c4e143a5907611fc340822e80c70764031437f8c0216ac33f429592520a521bec7c7066f0fcc22782eb84ee299a0e4cf770f3a26a41758f7313b6))) (q (q (ReplayFast.packedGroup 6 0xe3e19c8461071d13663c2826689972fbc5a344ab95a212aa25cc98b10e5101e2c985890c690fee157840684b7096c1fd44b79bd62f747818be5031a2d1c552422d9c7637ac7278a4d17c22f7411688f2893b06ac1a1448789ca1a4a23bce3b17c2394413b853f158911ae31884a90825115e04b84f680ff08d403f42858c820a1409b437d9c7637ac08a8e4317ba01940d5837c841b1e2c46d820c86fb0fcc1578e3b06fa0fcc203c4e90da10f9641887c087a70894111831a87a3265433f43c797c623d41ab43ad80b622da1c7c47f08a90e065b2891c86ff162c5f543739c762d1c4ee895707ee1d9c1b942df96960b7c4ee89570ece0fca1b9c6590b610d764c1860e85d7184c36d41b597fa0bac0da419f9fde067a18cc3cf0631064647e8190869b107c2ce433d8ad60a0a193c70b09850c7608d8750862f384c70a820f0a82082414142d38e0a071681081c4852713cc14942cd8d121ebc3f940f981f2269c45442b79bd60452156c46d0a110a6e4d282b6852713b41a84283881610445fa420b885e0702005c53900162f6c2148a470e2226445ee862b04162094340817109b6235458283211456291c3888991118e0d343498283111e09c43418aaa85072da44438bf684172f6c0438bdc839b17a410541c981ba1d420e2c103203206a42d680dc83833e240e641bb9c121cf20dcc699202d06de2df849c833f16fc8034181837211da024c049038104d682687a0823b41343ca411ba09a1c1a081d04f0f4103b6827879481bb413c38340ab81261bda043c80717c501e6063810901d9003600681b680cb009c19e406387022f9a013c115080d002e38b802717b62f9c1698ff900c63f947b580dd020606040818bdb026a009c3188be701ba2f946bc817d06da0ce4155846d1e0a3dac73d90210c5a316c31382d31ff2114482786a71f2a018c7f285e917ba37ac4a28223100e291427e88250f66119478c8aaf17e6123c4d480650026005406480810016021c36580a904c2082c170849b13ee2e1c25a90191326401455886211c02276c3f28f8d1eee121c08e889280cb018c5ee88071ca237ac52282231cf64084228904f00ca224c03c865910f60fcc72c83c680f337ac5228bdd100e2f9418285e91cf6114403c84b10156085c1638ba111aa046c537827114361ac4277411b97ba22b4555812310820f2203ccdeb148a2f744038be51cf601e40a18a6f024a005c01a82c70806286c2a084ee80f320945228e7b15562ac409d8e010ce604943f282f5023501960318fe51ed61a9c5f2836d05563c1473d817d1bd6291427e87b308ca3c645578bf3091e26a44128e5117ba088c2f484871eee07147c68f6113b62ee431090050f3e2e1c80c900d201e0c9405485c70a6a04cc0468551041627dc03c840d00ca1f241418ba104e22ac47008d69066506067aa8be51af205f41b682ab1e0a39ec318902108a2413c3538f9517ba37ac4a28a4509fa3c643d98aaf09162fcc5a5848f1eee26a47c689db0c42060480289850f3e3e245c38f7320323d7c05485c7112619642a882931ad206aa08ec6d10525046e2a08292820704d40318bdb004e18c45f380dd0fd2045c14d829f09e22f946bc817d06da0aac7828f6b1cf640841698ff908a2413c3538f951fca2f746f58945148a394427e87b308ca0f4c72c83f31e1a119c0dd848f1352126c5c39019200a18844ed8f8d1eee224c24340dd804e2f6c31880dd17b9009e5ee8f6b05a63fe4228904f17b610a43538f9500c63f944568be7005e408418b8be51e0a1fa423682ab06720db46bc817d063a0f3c4cc8f551bd629141938027104a29c41c7819f09fa380473d87e50f663c642328aaf06ba09745a58551091e3ddc14989a906e5009e0318fe517b60b4c7fc88ad17ce00bc81083171e0a1fa45f2846d06720db46bc817d063a26641e78f551bd6291419382ab1ed6114482786a71f2a3c64245825d091e26a4081892106ba046c08e8027103a12e42b440279ca213f41f28e591cf61ecc013410380c63f947ca8f6b0d4e0c741e78f5517ce0c5c5f2836d05563c64245825d091e26a45ed82d31ff222b401790211e0a1fa423683391af205f44cc8deb148a0c9c228904f0c560ab435583ad0aa219d40e48b05161e157c73d8d7902fa291427e8e511eaa3dac7fc8fe5059a1ecc806900f004e2b6c72c83d10f4e1abc08141c98aa204740be8deb148a06242b28e010fca1e9c73d81c915ae394426f837e87cb1adc6bc83d3948a0f1e6b4840686bb018c7f28f6b0d4e0db41ae43ad9ed61a9c7f2835d8b8e0d7473d82cc86bb207446686e9173e0f941d682d4864f3dac228904f0d4e3e5408b89f50dbe0a7c25a82e108aa3c6473d845705990c765f3831717ca11b422881350a12032406586730bd6104a18bcbe7005e2f6c06ecb1101b90b4e22887dd02690a6655c8abb04d90726456881d071e136209acbe1103a2f6c37488cd026a0334424413597c22f9c5cf881d10061ba409a8c5b09c60c7420b82ad17ca080c2368298826b2f845f3881d0dd223342d28b9f100618ac214813517c22e7c40186e9119a11b419c85090ad211544cc89210d560d7209acbe5067e0c7437686ab0a0a04d41f2891f121a26643c885d514861cc40e4831685330ce41708458839322bc586881e838b3f940e440dd915a) (ReplayFast.packedGroup 6 0x4045f1410d97b61c4408645f58192222a145ca231cf60a2c19b45ed94da19c2128c25117b1178e5ed8bdd125e2f8c0808be717ba2f642f5822310422f8c5ed851b17be23441a9855d0bba2f745ed8bdf17c60d644c784b9107605422eecbe508da2a722e0cb5306b11106055824c821b2f845ed82390219074e22081d28b3714cc168420b9eaa1a9c105457797be186403545678032007c01080508a7f0e345ee43fb858e2c441fd8be48a73248c13689f485070c0c1418408889f002c71d8d791446141c22788c085a338ec16842c185822f7a289cd790b8112f65ed86e90e52199402a44b99286234a256c30d02120e6a133cab904cd0e6e376839a87bb0f744c8850888a72f8406d86c487371bd41cd445193de290c25a444d88da10661bd86a286e717ac3f28e3b17c239441a18a0706e50b4657e82d10bb50c460ec846d07d2137418081250ce60c421fdc33900f50fb65ed8be10dd20fb418f856687db2f6c5f086e9063e22521adc51b17c50ace159833b852212e45f041b58e4206d2160ca31101901ce039815d09f108363418760822f045c106428197c209dc7288e3b02fa293c2ce82808017002c5ec42ab97ca3c141b6825909150a8e5228bdf1bfe0e34256428b9ad20662140ca4506b50806011801f04020a8a13fc303081102c625e80b0836b38ec5fe83fb036901de08a8507171638ec090800b1bfd01ce03980768017002c5f141c98bd611aa04cc705013105ee3d1817a82ff3c64031417b872e1e5c253414f891e15dc27741299bfe05fc5ef40998a2614b40e4408797c602644d88be300162f7c04382aa81672f6c5ef8687029e18ba043cbdd17ce02645f28be300162f7c04382511f2a11b419c8c5b17b635e4548828b019a1a7a043c09907ba12a45f28be706762f8c5ee88ad00162f7c0bd83ed04262cac2368c5b079e09445ed88d10712021c5488ab10ac6088c0668129124229bc21885dd109a0e3c447859b096a15e45d0806b04c20b04140841b0832227c481827f0bc62ba44e880b3089a20f44e143418a26072629f81c886432f543e7409981322f8c0058bdf05571b8c5ed409997c6002c5f2825108da2f9c19c8d7917be2f6c46880991f2a0c84066845905c22f74145cbe317ca0aac1b6800b17be234419087090e1a0a5c78c848b0c56114450d8f6b1ad201147828dff1cf60e34109895302560fb40238b0f13be105c4478e51069a3f945c687b30fd21d64557829f1bd60a2c19985330a7102665f1800b17be2f94128809915222f6a04cc34108da2f8c06684530c622fac04c41c19ed61a9c0e9842f038215f22f0cba1111d09465f1800b17be09445ed45db8f460d161a2879715f916661708bdb0dd21ca2246cfe50906186c2cc426b97be2344135431d872e12342db831c82ff2f746f5817e8b7326442dc40178bd223ec00b86728ac72f7c3fc85628b930b1c03d428b9ca22f842e4828a8bab37ac256459993523f940318598817f2f7433d87f9105602fa256c7e5066d02fe2568bdc811b023420680be8957296c25544ad8cf612b2095cbdf16560e2205fc12b017d172e0d681530b9517260228dff17be2f746f5838d0fca2e2a2e1c6a716cd17060cc88d885a327744bc8b0105a101361f9804d066d0bae33282eb024d012652880488b7f107c02445ad9446107a12ec0630a66097457e8f7314d62f542d643378e420cda2decbdf1656190a0e2c9db0f7e07122dbc5190d4d16c626f878f1ee6074a29ac9db0a6906a67ca89db03aa06a22d7cf95155e2d2c28c89db03aa2e942d5c55f15e106a60db81030352037452987bf15e114e61cb8f051772138c29c453583aa157a18ec9a913b6168a11dc3b514f63fe4543823b0639124e1cb84931352126c35385348a731e3c4ed84931ee626a450485388abf157c2d545ad933607541dac7bf094204d43a8811b0c9d0d161a283b48b573f942be44918d4e1242230c19f150e14145468461202a2a140dc45a38e0a2a0c18e4119823210c436145998a6614644ed858b0e0a266c5438f7302062bf40d4895701ba0a7c529457d94f62a1c081857d0ea1162e7f28584863b04d4529831c8b1329ec543813503522b8408d458594f62a1c08181a90afb03745704539950629ec29c45798e5e15e21c4c65118e20e222bcc72b096915d62508a8d0ac907160ea81c487f33e541fc87be85a71a9c2618f0502ca3c6428c8533037a2bf4169456589ee117c3a8446188be13dc0d4430d861a118229fd01503d112367b5848c847b1f7411e44618cca1182169cf7309362f5416941c589420712233c467169614644ed81d50f462bf47b9899b0f7e1284081853f0351157e3df84a102061d4429fc0dd151114d628c810313b614d43a845398a26294c0e445358e0a294c06e4523802200545dd43e587ca2f8a08ed01b023903b680d80ec83d3406c0f44513a03203b2285cfef200114167f686c888cf3c3c23344f7a0422ea2081d021020504d6810813488bf408422f449397e6124a246c48d0925097612e8492891f2fcc24744ef891a123a248c48d0921009e0138ad689cb1e9c56b44a78a16129a271c50b1ec1137e5d78f60831b06345f3407f80fe2faa1fac46d07e911ae2358bea880f160c20343d187a22faa26ccb970a450e061c08bea801b008400640659bd60192230c4d9024d)) (q (ReplayFast.packedGroup 6 0x198c7f2892f15da2f841e98f6b1f2a38ec73d8a510b3a1ecc037806907f62bec6bc805080df014c7ca80390cc63f943538b9714da2a844ca83a1107228145ec8bdb17ce3c641558be506da3dac7828e7b125e2bb471d8e0114a216743d98aaf091e26a452184510dbe0d1c138812704c21fa413681fd0e9600245f083d312b2277c1a98331057e35e4028828b15e62bec299812307f60e5c3228519031e103c3a089db1ff209742d18163053e041c39d406997c21a3c45d8b9703f9014e01c8bdb14da277c4ce815f0e220e04266845d00a62fdc5208a291292251c11a88c280a72dac58788b30e010146557803916562ad454d8e011ff2403c14585330639012601c8aed17c229b45ec8b97132a0f4c0fe8820807f001407484e680132fac53680090ca900e65f1803917c22f6c286403997b62f746f58be7048200e4536805117ca054c5f18f6b1e0639ec0718e3b0d163804024879914a204042c6859d0f66119478c8aaf007e22cc4ef8ad31652133431482771ca235a415b850707e6053c2998b9716220a845538235035e3fe47ca812100a6048473d80490f3229442ce87b308ca2abc72882b70a0e0fcc0a7853317b2006c00e891912ae04c41a18397168e146427189db1ee607544cd87bf02b6068c6bc405380a63d544ca85e30bda0afc16f82d11fca2d946c885191ee626a424b8a5713b6266c6bc8a430e0a056c43b83470345014e5f3824117b229b40288be502a62f8c0298b9715a62ca401f88b30d1e0404266806913be038c11183cf0bde024446e87d1043625c459d806f019604dc4ca869313da0c0c0ab867302d213d201cc03917ba00fe0288be504820d5201cc03900a22f94120805317b900e634780511e0639ec0718e3b03263804024879914a22f7c0ba8be70b1e265478c8be504822f8c5ec8bdd1bd62c4415082b7024214a43d98465155e065c48c8957066e14cc1cb849103ba298c5b78aa7046a279413386ab0ca61dbc2ad803f0072024c07d41dd81c638ec78c80511e0609040a98be31cf63e547f2831913523d547b58afd0d4e14641908f73133611841b3842f168e14341a1419783262f745ef817517ce163c30680e304462f8c5ec84a30bd620842ae828481f703ec60f80f0832701445f282410d15056e2858a650ae9038e120805117ca002c158406188920204092405197ce0ce45f1819310622f8441c883b169e2d4c4148b55044a07741208bd908da17ac4108bdd140a1fa4028802107f601ec1d383c115f615bc26e86851652010c4ef806102a63e541208bd9032608945f1883117c217ac414882103ba2f9c5a9883b10720ce45ee8a050fd201441fd83c10d4e3dac78c8f051cf609dc71d8e511af200846f58a450a0e0fcc299846d143638043f28b5517b62d3c1d3839f0da20d0c1b68b4709c63dcc4cd818102fa293c2ce87b309021bf4557848f02f614644ed81d50d0a01ec2b7830115ce2c2404880d901c63d541178d8f1ad2121423f81970496173c0ad4061848a09240b08157098e0a2403083d7089222cc24382f706220b6c27a8220832709045ec81930016021c158c68b17bd09d631384048327054c1bd824117b211b413a822f05c217ac1e381dd146e39ec71d82bb1c0229446b482b70a521ecc15e8be307762f744ca8f9514da04044ef81af0802064c15888b317ce3c6437e836d17b635e47b582bf0b1a235c3538b9714c21a4c6c88e5110ee3f944f48199089e1b44054826117a6053c1a18649135205ec3d18ff90a32126c4ed870514a6117c3a884f7202a14b44cd8f7315fa137c7aa8bb900a60d2213ac37b04822f641dd8bdd17c61ee45f082230bd61a6c2ae882117ce076453689df11662f6c3da88d7118e26540ee846d0bda2e5c3498b6504ea09b45fb89231486114448489cf0e6a10d429184f50282055c47c824501b21a121e3c15317b211b42e6822b044e17145e843bb97be0aea1acc05104ca0eea15dcbe317b604041ac41dd932a2f745f182410d1e2f645f3833917b6077448d892f044a2d4c41d8009106220e41a984cd17c20b0c15c8c1511ae0f1c1f2824117c61a3c5f38bdb12362d4c41d8839125e0f1c4188be1044a0aea1f2c5eb140e1fa40308b0f160a0fec1f4864511721a4c13682751246049c09d84490a4611cc092406182a62f9c1208bd90fd22f8c5ed891b10622f842f58a0700120d4c4688bdf16a608940ee833908da2bd44e183c90d0a048c1d381d902de08d432280610286044c45c86fb09ea0b8411743c78dda02221cfc6df13ea0b6a15dc16117b20b0c0a9833908da17ac3f48a0705920a3432281d906021a1457380df045e11fc2e041719ed61a9c5ca415397b6054c5f1415b9506067c2828a53202a15920a9c3e517ce291c38883c717c20cac1208bd90fd229b45f2833904a22f74266846d0bd6281c111899502be277c0a982410e220f1c5f08a6d04a20cac5f28bd917ba26544ef815f099a17ac503822300421574146805103ba10041a982bb05860ae441d817108ba27cc13a89e9046a098439a875302ee05bc2a74153826e01ec1fd86bb0ad615bc303852f172e251c11a891b0ce222cc5b2869314ae09b44e789d902a6248c559815b073e170624286d2878f2f7c1208711078e170430745f797b628845f045e396de298c33442418bee2f6c2f182408bef) (ReplayFast.packedGroup 6 0xe9c05780531eaa3c640108023017a027c5f3803d127e2f941d380af0372088c05d809b06a20b1c1e08a730bd6038a05dc59317ce00f449f8be5074e02bc0a682191212016c5ee80ba817b0e8c1f788b7013602e47fc900d17ca0e9c1a8805b0d4e0aac7b5861b1e0a27740dc825104ee088c71d8371071635e47288deb148a0a042838aaf1696146473d83f30a662bf47b98bd503aa0b4c0fd823681772f7c5ed88d11342291c0f98546814f39ec1f9409f97ce00f449f80210046177201ecbe70042008c01e85dd017902760ab825b117100f6057809d007a164c04f8be6813b02bc4c8809c813f172457b409d814e027404d890f06a2027a053cbe701820b842118b6d17ca0e9c48780a707c202ec19a8be481832f9c1d183a717ca027a057c991013e2f9c19c8be4813f2db41b84053837217bc0488469015e2f9c011846900a602f45f283a705fe008419c8403006a03040dc84690bde024417f809f018503065c782e3074627dc1f581b91322088c25a826108760afc10240bd89862f6a029c1b917ce11a404885ef0446164c02981b917ce11a412880910bde0d3c49f84030bbe2f941b180bd124e29cc06080c280a7014c0dc85ef015f02bc05d80c3879e1022029c053079e06e2029c0c3050a15142a480528187164c5f282ef05fe0e42060c0910bde088c205841107d6014c02880c3018221f21c8caf717622fe427d42ef8a7a152c2ef42858a562bda103c22305dd07a634788fe83732f7400441358e220d4a08ec68f0cbd0376285828501ba2c1c0dc81e881db2f6406482068073162401c858481bb0374076811c82070374081813482db28bc0b6431d863a00e42494389896e2f9a1c1c4bd17c103e607c8bd8802f005c5ec43818a262f621bfc3dd13790bae38a82ea8477090411d436b801611da194c329010d0c2e185808686cb16ec0434355802600541ed83f4868311f41a0407380e62f621a4c10908a5053e0a78be6868b0e245ef42f18b4e19f215fc5f517b102fe05f8086857712ac04342b1876a00e42af427987b2148a131c5a1010d08fe5a1808684632f5c0434229844600e451641eb896200e43dd41e3868a2f9a0bdc17b17cd06d62ed8be6832f07ac043416985e2021a08bce3b036902ae29482bd0a4d01be34789c280db1f942cd406780ce0f645f185250561019e03383cf0575019e15d804d857e110c066806d084a10fc0338a3f17c62f6427a8bdb0282179c5f3804d147e2f645ed85e717c613d40a082bf019a01bc51f8bd917b61ba427a814117c60afc06680ab17b62f9c5f1835b17be2cac34640ab8156045c11489210cca08fa08bcbdb173e2f8c5ee812b04d501be19f82790156250c21e404d809a146c5ee823104f101365ec84f5019639ec6bc817d010e38ec5278f6b1eaa1a9c5ed8f1917ce0aac30d8be506da3c142f38bdd1bd6291429487b3155e2d2c28c816902e22bf4299867302ae17ac164806f04c6393c28383f3009a226c3f281171c0105a64ed81e317ca08bc16781c51ff21d8c0b48196867704e43c1867302ae17ac164806f0676098c3a3427997be076c3c58b2b0f7a199211fc6c7024d02ae0a08be300160cfc0a886650156195a118cbe317ce146c37484510bce2e7c49082a104e208a452589f30aee249210acbdb119a2f744a98bdf105e1ba422885e7173e217c10a821112420a841388229149627cc21885470aee08fc0cd421597be2f6c34486af03ee08542a340ab8d1e1ba4055861683b723345ef82310f162cac346874310ba049c13c81da868315bc1618404832f021c0ab85eb032e0b243048331048a036434282a50ade1012198c0df05720b0c275431982be393a188c70505a7126c0818a5301bb03743a842bf85760f645ec822709e90aee51f85f317c50ac63dc8be285432e7c101428b97be002c509411b97be002c4ff4087810e2f6206ec11b0072037212ac03917d60952004c00917d5026601c8098839300e40e4428580720d020e0c0390381099e01c848c838b00e40e2425d807214d2076c03901d9095e01c8466847b00e411e41038072040a125c03905a5090601c857c835300e40d44235807216aa117c0390b15088601c85ae843700e4235421780720dfa102c039151507f601c820483f700e426441f1807207c20eec03903f506be01c8256834700e41b5419780720e420c9c0390a1d064601c847a82eb00e426a4169807211ba0b1c0390789057e01c87dc82b700e43f5415380722ab2091c0390965041e01c8412820300e42e940fb807218fa071c0390835024e01c855480df00e42eb406993462faa029c0390729014601c8216809323f427e859d0322293c0058e3a80132654004803900922f9c0178bdf0ada24f44a18235063501265ed8bd900a22f7c004812b11a2254c5f38053007229b44f0804880a717740a38b9705a9014613d800980722bb45f08a6d17b22f6c497800914da00e45b283d08013014446b8b931652002432a8be707062bec1a982250fd20fec34788bb132a07f2028cbdb125e29b44ef803915da2f845ec8b97132a2a841e9800907421d2c26688390d2628145f382710fd201442b8836507f601a2028cbdb14da277c01c8b97001213344ca874b17ee290c22886df068e2a841d08839140a2f645f38f1905561a4c1368be506da014c3f48f050eb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3461c2860f14360d3c1638bd917c2002c2f58a0700f604c45f2836d1e320aac78282771c7639440af803f1cf63fe416286a71bd63e546bc8d6906fa0a045268f6b17a614cc56280e7072e2ee40d04071825e01c2067c01517c22f6401385eb140e088c347856707ee18ac3538f6b1c7622cc455839b034e1b9402484510f6606b455780e713520b4c38289db0a320e5c299841d017901ce1a189db02f6146202bc03d040d00fe03d87e9040d009e5f181b8802b00545768be2802b00545f280d116562f745888bfb11a90056068811d17ce2f6c19c801517c6232c3c58b2b01b604ec2de86330e1a1a2411283530fe6009c4918489007e07940ef8126807f0e640f081e7024d009e5f3833917b211b45ed812d00ce015c22d8d7902fa2f8c06d80cf02122ac471d8a4f11961c341a9868f0f162cac34487f30c6608942de813b1f2a005473d836d1e323dac3c88b9f0c561ba43578a43020a35a40a48a7314b60bc47f285a917ba01cc45984b90ae61fa414f803f1e0a0aac0698deb004e0df43d9853302b22abc0f281df0ef2049418a8ff9063905665ee815903c2079c2888779086604942a38147177d056645b82530732145445d8abf065a1d1a0a4ca1b0291049e09381498f562f72093cb2b15f629cc13c826e81b72f9c5ec8bdb08da2f8c46580d116560a5c57980db024e044c09680cd06a6034406d812717b62f8c595829715e6044c50d878b16561e445cf862b148609c456489f30612295c5ee412d867215a462d805708b1036e5f180d1052e286c5ed80db105a0ecc096401597c603445f38bd9002600540a480d1023b04745ed414988da0ce41ed8bdb0d960b843c886e912420c7c09383b30cca25b4096c91b0e5904765f18b2b0b02232c3c58357025a20b4537811d17b904b65f1871106b9047609382cd0e1d03465ed811d132e03440008be3105e1c242f381da823b002c3738997173e1e2c5f188cb105e2b64438822305222f6c384811d088101e65f1832a80ef2b140da400397ba2f9c0e3825102be2f845f185eb17b2128c5ed87110f82126446682ed0b6a20b40718681174226441958a470e460b9451a8877124609e40a481850006128c12885eb17c6057c5f08bdb119a1c442da80e3174226440ac84990f8220b4340819d0c3a3dac353832b1e0a2f640e382591cf638ec47e8a4f05ca291c43b81851bd6045411e87b308ca186c7f283cb1c9e01dc78c8aaf05be14640de836d0d06226c3538f6b1e0a39ec1288e3b11fa293c6f58115047a1ecc0af8e4f17b201dc1f981650a322f8478c853315fa3dcc0e08bb9158a1e9409080791c01000e4da80030d760b5c1b084f5025905260a484d7041a04e201cc6a71ed60b7c168851902e20c8401c40bb88ca093c29984a709de02ea0f9cbcf0b8609720d0c4e302f314640bb412d825a269a0bbc17104b9042e1cb85b681cf123c35340c5865e0ccc5f040bd97c2394414e40bb9352027a05cc7930d4e1d3a057cbdf001638ec08d8deb022a14a204fca0d05a5026e3eb8bda812b1f6c5ed40539ff206e42f5802f807a06e4128805303720944111803d17ba19140c78bdb06562f9423686050c162f9c2ae8567012a0b0c15c8bdf11be00bc04d8a5b16161ccc4e1834f0d09026e5f381b904a2088c01e8bdd17b6157404a8bdf005e39ec71d8deb0316293c492859d0f66182c2b382b90c0a0cac5f282c311be0d4c4638e010c8a063c236862b1322291c5d082771172026c7f28f6b0d4e2f9c78c82ab17ca0db47828aaf091e0ae416188df011616e44c88a47068e0d3c34280e713861bec1638b0f12460ddc2e58909060a3d5405e409b91aa136c1638b0506721a4c1ef809b139e27a402182970e6a05da04dcbe50d76136c19c8693066213741a889e908920bec130888080a7281c09b4047837a0c4201ecbdd1bd62f9c04d804717b606e402980af007a24fc04f8bdf01722f9c25180ba81733fe408d8e010d4e3d5478c82ab1ed6186c0108277018a02e4305893f17ca094411185eb00f60c04573856f09da0b2423f86c081733f9458480b8818b06e411184370876054a05cc18b1ed6277401082511c7616e436880bd023e14a473d87b2808f027c0578be7007a24fc03d8b2b058e16045f2830115ce026c17083a7029a06e4128810b13ea151c5ed846d11a21b941ba86ef00860f5c06280b9008d03162b785eb17ce0e9c1118179018a11fc369410b85c2273c5ed40bd84a238ec21d80c1049502ee189858f0a4219aa04dc1b900a602bc01e809f01762f7413b8be71e323d544a48947127e18347fc80bd17ca0e9c4848923013602e41288e3b1bd6062c5278be7127e2f941d38351058e40343068ff917421a9c7aa8f1905563dac30d89911e0a27740a68277143a11b473d89ed02160dd43588043008e380408f85290f662abc5a58519018214cc57e8f7317aa075415882d304161c142f58bb91fca13b405180c39af21f941a140c18316047c73d894712920fcc19b85070fca39444da8d7a808f011c356854714e60f5c2f5871a817b1a9c1558f6b0c363c144ee814d004206e41288e3b17be011c5958a511fca2c2403d82c71bd625b40c586f90a5202f4728850717fa39ec55783f3169614cc28c8afd037a3dcc0d082d2817b2f7c465877f10ae0bac09c40bb813e2f9c01e893f17ca) (ReplayFast.packedGroup 6 0x39ec7008a231c76088c03c80bd1ca2057c7fc811b0a521ecc3538f6b04ee087c402855d1ad215040cc836b00921e8c28c825d02e2137c0c68dea811b00545ef800b0bd6088c071860517422f6450381310d4e39ec08d8e3b1c0235e451185290f6601e405e8bd31ed6053c728815f1ff209dc7ca807f124602a45ec801517be002c2f58a070262057c7fc822300f2024404a8919041e1504322808d10f9025600a8e011bd61f943538e7b02362f7c0058e3b144614a43d980bd17a63dac0a78e5104ee2f641a180490f46146412e809502e102a67aa80630a32276c12e81d502e20b4c0da8705158a3f9431e8d690701027e1dc83bd176a305443e409589be02266b4818c80ff09e43d6806c80ef00545ef800b17b2057c7fc82230bd601e43538f6b1cf638ec1a180490f4614644ed825d03aa05c416984df0e0a2d1c7f289750eda134c1c383c880db3d54781822080932f4c00582231cf638ec031817b1eaa0d0c2f780788073250c03f400997ba250c00480391ff2085c054403997b624fc5f38bd9002a2f7c3768141001201b42248deb07b213d45fd8aeb079e3d5451f86a71ed639ec2f58b2916463c647ca894319260a2c08d8e010422088c03c859d00721ecc0c386fd0c36012415b812100ee3c0c4ba846d12be00d44ad83c907ae211c4598487021d01b65f3893f0d4e3dac73d8f9517f6250c00a8bdf001638ec08d8bdb1af20844511821701563fe46528bd900da3d54044893f00e602543e8406d8c3601b4111809f0fa502a61088bda813f3294044406d802a2f6465280891af2288c49f8bdf001607ac0c984af069e03d47818bdb0dda17ac71d8e7b09c2027c73d801517be002c0c984af03d617ac78c8ca51c7638045ec834f127e1bb427080f517b635e45ee80791e06288c6f58e51017a01b204fc07902e237ac05e8281092a0972024c01502362f7c005859d051639ec3d9818717b237ac0c582171ff217ac11186a71ed63e5471d8e010eca1db40c784311fca0a340308b090152246436f811f096a02f4226804880f3002c43288cd0d7e22f4148818e80731a9c7b5801517be002c71d8e7b023638045f38deb0316154408f80ab0c3614a43d982dd1e32085c7fc8f951ca202f4283806317a614644ed81d51af21f941a187a304ae3f9401c4077802a046c5ef800b1c7614a43d9828b0f321a9c7b58e51017a018c29982670a320b4416781710389015e2248174804f3f947ca801517be002c71d8e7b0236380451182bd0a521ecc37e86a71ed6186c4d485eb1e322f645f08e51017a085c083850717a63fe42248deb11721f94146803900c2033c3d14015802a2f8c5ed8429010e2cac5fd802680933c0c133402f836a05c2013c015010e0cfc5ed8b2b12e62ac200acbdd005e2f6c595802700ae2f8c1a288d10ac618ec71d8d79008a005473d80bd17c209dc1a68e510a0e2ff40248f05049e2f9415381870906057c7fc8f9517b22f9c78c87e906da14cc14f8397092201e42e189db03aa0fe41694049805e37fc00a8d79008a0d341538be104ee394471d850717fa061c01380571cf602f42418bdb02be3fe47ca8bd90bd6281c1118b2b1ed62f743538be7068a1f0c3c9804917b200545f080270bd6281c5ed802f1656015c5f18bdd068a1f0c588862b0d4e3dac6ff8d79008a0d3415382771ca238ec2838bfd030e39ec05e848311a2057c7fc8f950c722fec5548f191ad21c244cb86e51fca2f4c0a7838106a611444d48ac5115622cc0bd81ad013d01260398f550c363c645e980490a32276c0ea807704ae2b1417340778d4e3dac73d8f9504ee2f645e980490a32276c6b4822f070201dc0b840cf877e0d0a03cce3b09be033c5dc405797b6009c00a8be117b22f8c5f38711058a015c03c87e880af015c5ec40d1817a0882067c1291589024e5f2833908da0d541a082230ce605d404984490c1622e415281b10d0a0e3c06f80d90c2d01ce5ec8be702b61f4425886dc80c339ec0c58a4f0b3a1ecc7ca861b13520b4c38289db0a32018c05e81148093088c5a583971eaa14cc0ad83cf1e0612c425783f4805f2f9c0178be2801b2f9423687e917c2002c2f58a07044601ec01f83e90c8a0ae4161858711720034305860502de0cc41a884dd05f60182006cbe50bd62f8411180e3001a19cc2678622805f2f6c013801501a223440698f19001638ec00a8e5117c209dc0c0802704462f645398a5b14e229bc7f286ab0bd6281c07180fb1cf60d4c7fc868f0ace00bc1938f95019e3e5400a8be117b2009c00585eb140e088c347856707ee18ac3538f6b01f63fe473d8fe51e3238ec728827703022f741c688b311560e6c6bc8d69027e069c372804908a21ecc0d681870dfa036c00e8131144602f45e980e7135237ac16981ab00e61c1206dce7b00921ecc19c8be117b217ac50382230d1e159c1fb86a71ed603ec7fc8fe51c76081c20e80bd17a6039c4d482d30e0a276c28c8b4b1eaa02441e785f105ee06ca067cf030f32059c0678bdc805f009c00a8be10d4e002c2f58bd9044623441a9868f0ace3dac302860b1cf63f9471d8be51e0a1fa429f833904b200bc5848deb007e3e5408a856f0ad635a46bc80bd02660a0424e80ba81a7034c5378a7111e22f6a069cbdb14360b1c307834f070a002c013801517c22f6448d868f007d)) (q (ReplayFast.packedGroup 6 0x394462d86270c5a2c4446a8be7082a3e54111827717b210041a981a7034a231c46b8d6900da063c3ef83c91eaa23044ba8063158a14cc5a381e303e5018603c8bdd082a1a9c00a8bdf0016088c0398f551ed63c646f5815f1ff239ec71d828b023616743d984810dfa01a448c8551053e01847f28a5b00ea2ca45ed80151cf601cc7aa80691c2a384c40d86b1102a265c5ec80850dca1aa422883c2810b2c4446a834f002a01cc3518f55139e1ac40344071802a2f7c00580390bd6088c5ec8a0700122f7458888d517ce01c478c8e7b018e00045ef800b1c76046c15b85290f6602ac03f8bd3010901fe7b580e680ef0e5c248407197ba25541fb87930aba0442036ce7b002a046c5ef800b1c7637ac0c58e01037614a43d980bd17a639442838bdd11aa0d3c7ca8bd908a2012436582e108fe273c360806d13e618740aa8f5517ee271c380404f801200e462d86270c5a2f7458888d5069e3c645f384151f2a37ac0c5801517be002c0af8ff91cf62f642f58a07044604fc71d828b0236380433980e3174218147b5809f0d4e265c05b8c150572013c00a8bdf00162f6460a868f001200e409f8673132e3dac5ee8b1111aa0d3c78c84151cf6031c0008e3b023605840ab83c9024a25d415b852901561ecc55780e7010a1a9c7b585eb0446038c5d08bd9044201fc7aa8923012e11a4204855917b5013e2c380a3051a39442ce8bdb0f661b9424086fd015206ec05e850717a6053c024804f012a191403b803b1e05013e73d811b17be002c2f58223027e19cc0718bd9014616743d98e3b017a2f4c728850718b6161c5ed86e50c5a189c1d8828d057230543478997140e181404f8ba1069e3e540af8ff900920254322854100ee013c0348f0312ea3d541828379029615ac03840b797be002c62d813f0ce6265c3538bd917ce088c2f580e31ed62e8478c8f9517ba37ac0af8ff91cf638ec08d8e010ace02dc0ab812505ee0adc09085410a5202ac3908117066e2f6c5e9814f0e121264728806900923d5404887ad05fa248c2ac8408816f2f7c00585eb17b2088c2b389970d4e2f9c316862701c63dac5d08f1902be3fe473d828b0236161c4e080a307623d542ce8bdb0f661b9424086fd0c3601a435886d113d214e417440a99bd6048204acbdf001617ac5ec8587076219cc11182f7024a130404a8303050610242bf89f705b502567aa80691c261ac40e582da810b02f403cc7cb17b501de3538f6b1cf638ec2a0833717b614cc384839705da14641a1825d168e138c0b8406982362f7c005859d0f661a9c7b58f95031638ec700811f017a018c28c825d02e206d40614039801201a42f2831a801310f449f8be717b200545ef80091bd62f7401c8e7b17f63c647ca8aeb0dda250c649800b1c760a2c08d8e010bd63dac3538bdb042209dc111815f140e01e47fc8e510b3a1ecc0c386fd1af2288c05e8bd3029e01b47aa80770a6635a44608ac502f6146412e817109c62d1c551837280ef2f740658f0312ea00d40798805043a0f22036c11b17be002c2ce87b31c7638046bc8a23017a2f4c728850704ee1a9c7b58bd905be146412e8171036a2b146b488c080931a9c7b58e7b17b211b42348f031eaa14cc16f82d102f1002601c800917f61bb44a18bdd17b6084449f8e7b002a046c5ef800b1c760d3c575862d0c4e35e451185290f6602ac3538f6b0446316c2c981411e322f9c7ca8bd90bd6281c03c80bd17a6053c02486a71e3200545ef800b1c7624fc73d811b1c02324c575862d0c4e35e451180ab0a521ecc5ec82230bd601e405e8bd31ed6053c728815f1ff2281c62d8b290b2605045f38f9504c201b4170843908fe108404a8e7b002a38045118bdf001638ec5ec8aeb044617ac03c80bd140e046c29487b30d4e3dac7ca8ba11532038c8078673010a02046f583f70fca01dc7098e15041e150410482830d821b4c7aa824d04421a3c4ba83c8812b017454d900f012a248c73d80151c02288c5ef800b1c762f6411185eb00f202f4503811b0a521ecc0a0834f1e0625d41b68279024a02140408deb03b21f9442280a904be063c298824c81532f6400a8bdf044617ac03c80e300ee384c10781d1039e2cca04ac0950a66403c08d8bdf001638ec7008d79144614a43d98bd30bd60af43538f6b044609dc5ec860504be063c6b488c1158a05ec05d85191fca09742c8817116f22df426584e2812b038c3398085010237ac1fb87e5044201dc7aa8541062e09fa036c6a71e322f7c0058e3b127e39ec08d8d79144602ac29487b317a63dac0a785eb04462f9c1a78bd9012a0a34147825f0486038c25784f50d960da4236806c812b1a9c78c8bdf001638ec49f8e7b023638046bc8a23015614a43d98bd31ed6053c0af8ff90bd6088c13b8be71f2a324c1a78bd9031e37ac3f28d6911822b140bd87a30a3209740b882d11eaa1f7c1b4868f01ae0f246c7897512c60e24271404981da049433982f701c6181402486a71e3200545ef800b1c7639ec08d8a23015614a43d980bd17a63dac0a7815f1ff217ac5ec8a0704462f9c806900f064a2b742cf80951eaa024423482fd10fa1024206847f016e0a5204ace0114462f7c0058e3b017a046c29487b30d4e3dac031851904ba05c40da808d86861f946f54049813e02345ec801517be002c2f58a070262) (ReplayFast.packedGroup 6 0x2f9c00d804702ba05ac100800b05f606fc0dc400b82ba2f9c19c8bd917b6032c06484a5019a2f74236800b09ea05040dc815f0f522f840718163003e2334304862708720d4c24c88df073a17fc02d80d90d0a0b2c47c404797ce0ce45ec80cb019212940048965087210d418a81910371006e5f3833901960324252805f09f225940ab8435062a13d200bc5eb0371000e73d8bd900022f9c00187e917ba00245ec801717ce0fec09b4003800200245f38bd911aa000c3f48b08800725244a380031292251c13b8be100d9000e0018e5100d9000e5ee800900061b442dc8bda80073c640008f05002a02bc3d98aaf0012005c12c8167009e06e40018ff91c020fdc1288e3b1bd603042998077072e006c5dc8ac502421e9200dc3f71fca137c2e181bd05a61c147b585b0802f2f6412881b90bd6281c5f08071058e2f74128815d037217ac5ec8a0717c22c841768bcb00023c1412c84791c7637ac0c58a4f122e0054700811f0a52393c2838bfd08ca002400d8b091e322abc73d812100022f945f3836d1e32013c0dc80031ff23c141288e3b1fca1e94053853300ee0e5c5628bb909be011c0008be506da06e4027800917b2137c2e181d31eaa11b40eb8016808f170c023407191aa251c4a4806d93562f6a027c04f00d300045f240618bde1312027cbdb17ba013c03087130931018658587d50d022352027cbe700c206e435380011e0a2f6412c8e7b04a2005408d859d0f6611941b68f19155e01fc7b58e0117c238ec0048bdb1af21c44511803d009e02f42a08533072e146404686a71e0a088c5ec8bb909c63dcc5ea81d5046a25a4105406180021fa45ec404f80122f6401e813680731a9c06a400980122f6a00fc4a30196019c18a819080331c34332400980022f941bd8061003e06e40008bd9055e39ec5f2846d002a38045ee8deb0d4e051c00c8009044a088c3e08e4f00d9002600c806900c223340dc8001010e17ac5ec8be508da235451b868f05da04d448d80710e1a2f9c416804f0011006603088cd0372000404385eb17b2022c5f2846d17ba008400c80cd01960324033807302ea0d4c31684390d1e214c124827310de199c078803905520d7c24f89fa80e7233411287b480d3007c0dc80010bd62f945ec82c7007201cc115822700d2032c27a867308ae09e2034c1470d4e2f7400081b9055e007c0308073044a1f041118e4f002a38046f581211cf62f645f2846d00d101ce16380390372000404385eb17b2022c2ff8247051a393c038cbdd037201844668135003e00041578e7b17b22f9423680151c0237ac353814700e101b60908068807301840dc800117b2022c5f2803902ae0584112822b046606cc0a187d714e21afa01cc0010372018401c8e4f119a007c1578e7b17b22f9423680151c022f746f586a7028e2f9c036868f026a01c66bc87e500d2272a036c0010372021c0ab85eb17b2022c5f2846d00420064124886f04ea0aa451b8be50196032427a805704f2025c3168ae7137501a67ca8fe5002a046c4b387b31e0a3c645578be517ce0db412c8465010e38ec6bc8a230a0e029c299807713520e5c0968f6b123e14641e589db0f4a2b145dc84df02e208ea01cc08702ae17ac5ec803904460ae416180690446055c5f284af099e13d45a0803508920204339406981c62f9c5f2846d04fa05bc1a884dd05f60122030c1b9000217ac5f2801517be2f745ec8be1044615741bd8069058e0182034cbe517c2021c14685eb17b20dec111818f0b0e00e416182b908da270c3428069098e038c0b78be680d32f645f2801506f62f7c030c00d17cd007e0dc8001010e17ac5ec8be508da2f74585806117ba1f544668b0b17b200045f2846d037223541bd8be7003e0334388804f0d55007e04385eb01162f942368021003e00642da82ed06c20924437866700fa03e41548293019603241d583a90d7a015a030cbe1051a088c2ae8587031e0dec27984ed07cd013e089812c8093112407681248073088c2b340278716070c09e83a507fd000619f800080231a9c5e340099ca201e2000c00900222f8406386650002026a008c009018e000401c8071002201c400a8bdf001600e42f5822317b200245ee8b1111aa2f9c1a78f19082a37ac0af8ff91cf604fc06680cb17b635e4339804f093207f402b81751eaa009c0ab88b9098210d40348a5b051a384c2a083c102e500460308071001200e400a8bdf0016057c7fc8bd90bd6281c0278bdb0e1200545ef8bd90022003c0058223009237ac00a8e0102421a3c5ee8be7002a2f7c5ec8011001e2c4446a8f19082a3e546f5818b1cf6002c11182771c76046c70081bb0a521ecc0398f1917ce2f6c4cb868f18b6189c31687090c561b941768353118e01b2039c18f079235a44ba8955155e2f6c38482ed1ca202f4299839711822b145a384e3010901262b383f71cf6005408d8bdf001638ec6f5818b1c022f7405481bb0a521ecc62d86270c5a2c4446a834f1e322f9c20a8f95044609dc5ec84991ca202f42838bd300e622ac4598d69012a012436582e108fe1b0431583f1139d025673d811b17be002c71d8deb031638040dd85290f6602f47288f9517b21f7c7aa88c100c62b143d181e3010b170c0bb40739cf6005408d8bdf001638ec6f5818b1c022f7405481bb0a521ecc78c8499017a))) (q (q (ReplayFast.packedGroup 6 0x8e78c81b48043006c0d78bdd003a2f8c28d8bdf0036008c3008bdb005e00941118991148e23444a98020805f006c111802f01c612fc0d1402f97ba2f7c5f188d112a6291c4c88ba10256223a016c0e90ee624d2010c01d0036154c010402380462f6400d8b250c622f8c080815f0fd2014a011c01d17c6146c00d825104462f741a5863117b217ac08085f90392182c1ed843700460c1c4868913004a015c45c80fd076214ec5ed86eb009d008e128801b17c6007428d8bdf039210dc213844707b618c4080860b17b217e42f584d9145e26441118bdd0696001c222875d03fe27c42a3802303d20392011c02500ae22e41d88bdb11a2013c13581950dd50076254801d17cd008652d86010a3e038c30a85e0803b2f6c5f1851b0042021c00e402180422f6c5f1834b0c62146c5ef88d11656006c5ec82230bd604040e485d907b2027426c84f517ba1a8c1a28b56804318c41a5857b0036001c5ec8c1f08c611c40108bd908da2f945f1851b17b60072010c223045217ac08081c90c1606c41ed8bf51172015c15c8031040d00765ef8be3003a084c5ee401d97c610a419f8bdf07362f7200dcbe700362f7c1ad401b97c22e7c00d805f17c62f6c5f086e9011e01ea00dc01b003a2f745f0878b17c6017c4658a3f17b61ba41a48503005a09a410a86ab04e20a84218872f0645006e00d8bda803b2f745f28be30c62017c5f088cb17b22f6c00d8a3f00ce179c22680710f222ad41a2401b97c60d245f086e917ce0d2c318805f11962f6459d805d00da0c7c20b838300aa04342fb82d902261a1c07787fb01fe033421682ad075d001e5f385eb17ba00bc02f8dff1bd6062c37c85bf03122f7c1c6803d0c622f647b5800709522f8c1a5801b003a00845848fe51f2a008c3538e7b17b635e446887e509ca1ecc0c380451eaa012c0838a3f0646254c3e184311e321bf46b4861b01d626a4031851913b62a0c1608e51018a1e8c05c809912ee0a647fc404b805e2f8402f82c0808b0d2c3188bd9079e145c0d7869d019a12245f0402f869612a401e863117b200bc1e7805905ea0642017c05f17ba2f7c02d8bdb1af21a1c0228005009618c4254802f05c22f7c5f188d1029a01c40358a3f020d00be0038fe5007a3e543188bd91ed600743538f5500be37fc5ee8deb03161be42df8e7b17be0e340c487e509ca1ecc0c386fd0c3626a40108b091e3213c41a58d6901d6018c28c89db15061a7445b8a3f0b0608fc7fc88f3005d012e5ec805b00be2f7c5ed8687008a13c46ff8bdd1bd6062c37c85bf1cf60e340c48d790fca13943d981870dfa1a245f188d11e3200f43188f6b000e0d2c00d801d00422c247f28f950d4e27740a68d6901d62f4c03f89a90096160c7fc849b009a2cec39783cf1eaa018c28c89db013205c40da833f079a23ca025c00500be2f7c5f188d10696053445b82e1009501360028bdf17c62344025c04b147e01c2025c4a90c622f8c10d83fd0692105c43b404580be2f745ef8be317b623440a685570271001e5f3834b00be2f7c0a68be317b6234400382e1010200f43188be71ed6008c35389dd00ee0f3c7aa8f1900963c0c73d805f1af201142d680791c7614a43d98aaf1696146401085bf0f32059c30d8f9513b607545ed800718ea0b845f2834b079e35a427489f509e200146bc804517b63d541678dff17c60cfc03d807d173e2f7c5f188d1079e0f6451f804d0f1616f4332816d03f221c203ec0230d4e277473d8d790b5a14a43d98aaf169614644ed8e51017a14cc05c81b707022b145a3842f06ce067c03e80dc810302240258be517c6017c04040898272296c1918407075902065ed8bdf0d0e2344595833f0cde1aac059407d82be3fe203dcbdf11a22f841ea85bd0cc901e65f18077079e2f6c2148a3f0462012c5f2805f17be05342cb82bb067e054437685370271001e03b804b00be2f7c5f18bdb11a228fc5f2814d00f201ec003863109b1001e43b8a5b067e0edc00386aa80f72cac5ef407982be017c0358bde80ef017c5ef8bd917ce00f41a586310d3a0b840e4806b97b62f8c5f08ad9173e1ba41f689930541012e02f8bdf00d60724025806d844a0952035c05f17be2f8c5ee8a3f17ce2f6c4688023004207641a5814d00d6160c189866d05c60c8c038406b859e00f43188bd91ed6008c3538e7b00be35e40228dff0b5a01b471d85290f660f3c7aa8f1917ba2f6c1ec8bdf17c637ac15180630a3202ac30d8f9513b607547fc849b0fca0e3451f88d108da053452d8b2b0c2a01ac3e1807109d210640268e51068606d40b883f901ba0d9c044842e805f00bc04c407192a61932036cbdb00be2f7c5f1842900da04ec0438be30b2e0542036c06d079e2f8c02f8bdf08920504038406d84aa017c5ef8be317ce00f45ec8bdb11a218c4036822508da1424066850117b901c65ee816904c6065c20b830a80db2f8c51f83cf17ba098c0cb830a80bf0d6c5f3403d97c62f7413d8bdd17c6053401e8bdb17c22e7c5ef8ad90692013c14d8b2c809f2f7c46885b907c500f65f18bd9164a007401e40479af22f6c56280b10459007e1e781fd02a60d5425884af0b660dba00dcbe50ac201ea00bcbdb17c21ba4466879110062e7c2d28921123e08e4355872903e9002e004800b17b22f9c00087e88017190400b8bd90012) (ReplayFast.packedGroup 6 0x2f9c5ec80210002002c011800d05f200742518339000e1f1423f862d012211b40048595006e03dc3d484d102c6093405a89fa801b2f74005802117ce000417c8023001a003c02482610f522f8c00280030672001c3e282e117b202442f783cf17b611b40048b0b002200ec009801517c2028446680a5056a005c5f1800500062f9c5ec802117b600545f088cd0022010c585800b00020be4006800f00920984092813f0672001c3e282e10d1e0bb440282f302221c3441680ef0ec2199420b84310c49005e030824501ee04dc0b080b5029a0bfc143880b056500560af80008027008c00585ef17b21f7c0c7806e802300040088be3000a000c5f38bd90042002c5ed800105f2001c0798805001a003c092813f06721f141708091079e11b441689250e1a1aac3b08417022617444fb81cc8023057c5f0400f800e002c0108bd917c62f6c01a800f044a2f740798804801f0004251802100162f8c002800317ce0ce400387c505c200042f783cf17b603ec0288be117421ba402e8bdd17b2008401a813b000e002c5f1800517b603cc402882f0cca044c3b0400d97ce00840058be3000a000c19c80070f8a11fc170802300020be400e862d17b202442f78bdb0026003c11384bb03ba058c5f08025001e004c0c18157010627ea003c00b00422f9c00082f90bde2f8c5ec8bdb019a032c06484f50f5207745f08bdd119a17c41a940019e3200145f180011e0a39ec0118e3b00062f9c0108d7902fa293c51185290f662abc1558ff906da3e547b5807f001a0044299810b04ba05c426f8bb90c5a189c002801517be002c5f1800917b2008c0488021079e11b402083171c0238ec6bc8e7b1bd61f941a18007173e2f8c5ec802117b623340058091079e11b40208017044606bc001801f0c4e18b42f48001010e281c23a8091079e0104182868f049a0dec144826506b20cf41a8401793ee20141a98271003100365f1800500062f9c5ec802100160f3c236800d0a1100465f1800517b235e400a8e0114462f7c0118e3b001239ec5ee8d69089e393c13b83f300ca13c436885d48017004400b80cd00462f8c0028be717b200845ed833908da17ac0068c5b0c5a189c3ed802702be002c18a8be117be2f7427a82ed02ae185c16480d9054a006c3424027804617ac00b800d18b62f6406580c90ce62f8c010800500062f9c5ed87db00a200440668f551af205f471d8a4f06da3e5473d8ff9002a00045ef8e011e0a288c2948f1901561ecc5578b4b0072009c1768d690052008c2f58be700420ce45ec803f09da028a014ce4f089e14cc57e808480370b2c00d400d800a2f8c00080230bd62f640658be700420ce45f18005000600545ef800d17c62f6406480cb17b6019c0398174801b00345f04017802e00467aa8fe51ad200143538f6b17c6000c5f38bd9004235e40be80231c76293c1b68f95001239ec00a800117be380478287e91e32288c12c8b09091614a430d87b313522abc5a5801113b62a0c120810302e2294c57e87050a663fe418c844e804f2f8c0028d7900023c145118f190051005e0028bd917ce008419c8be300063d54236801718b611641708f19000a2f8c00180011e0a35e400a8a2314b62f6c014879112422f743ea87330d56009a014c0050d4e3dac01082591cf6008c71d8be300062f9c6bc817d149e14a43d984650c360db40688be0804b296c3c88ab500ea2f7200bcbd917ce008419c8be3000a000c7aa802317b611b428486a306fe11541ed8017000a00045f140179e0a3c6400b80050d4e3dac5f3802106da0964245861b1cf6008c71d8be3000635e40be8a4f056e14a43d98aaf169600447ca802502e22bf4299800517b6008c71d8e7b056e02f400a8b9f0bce0c3c70080231c7635e473d8bdd0796175200bcbe1119a1ba45cf85e7002e080c1878225105a19942cc813b0676112a012cbe3000a000c16781a8801b00342b58092800f35a40034023800a2f8c0008086804300145f18068803b2f9c5f1800500062f640f8800f0725006e5f184ad09321c34384830c800f393c71d88c1008d00165f385eb003a00bc1e7835b17be2f8c0028197000e10c404384a9147e2f741a5863103de28e451d8bdb11a2006c5ef88d117ba22b40cb808701c208fc0388b7b14961a8c2b981ed107e066a00dc2d517422e345ce80e30ae6089400d81f6803b001c1ad8bdf17c600140cb84a9005e0f3c51f8025003a0d9463985430231006e2bc8500800f2f74002808706b62f7c58880be800b00147f2802f079e1a9c7aa8a3f00420d6c6ff8deb03162f7c5ee838d023e107c0128f9506963dac00e801b000e18c473d8bd91c76161c080812309b217e415e85290c8a182c0518ff90f6605145ed83b1017a120c30d89a91af21f941a1817f0a32276c014802302e100a67f28705094202642a6839f0b8d00165ed835b17be2f745f1802f147e0f3c00e88d112a600a4012834b0036001c3188bd9005a001407089f500e20b842f585870c8a136413689230a9a00ca016cbe3005e28fc1e78bdd06b62f7c46889530052009400d863117b217ac26c8587005a0b52014c429046200a2017c1c9003500a65ee81690fc20ca2012c01b044600740568631095213640e485d908922f740148bdb06b62f7c5f188d112a604ac1a5801d0862223c136854d0855)) (q (ReplayFast.packedGroup 1 0x2f645f1800500062f9c010833917b6002c00082f9003a18b431380070f8a11fc00684a300121a3c15c88050a3a089427f816313f500265f180050006) (ReplayFast.packedGroup 0 0xcbe30372))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 21, ReplayFast.get4 done.1 0] = [0x400088000904000000004001000000000000020084000000420100040000000, 0x400088000a04000000004001000000000000020084000000420100040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400088000904000000004001000000000000020084000000420100040000000, 0x400088000a04000000004001000000000000020084000000420100040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 21
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000904000000004001000000000000020084000000420100040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400088000904000000004001000000000000020084000000420100040000000 (by simp)
  refine peel_all [30, 44, 53, 58, 86, 91, 101, 156, 170, 206, 212, 215, 231, 235, 250] 0x400088000904000000004001000000000000020084000000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a04000000004001000000000000020084000000420100040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400088000a04000000004001000000000000020084000000420100040000000 (by simp)
  refine peel_all [30, 44, 53, 58, 86, 91, 101, 156, 170, 206, 213, 215, 231, 235, 250] 0x400088000a04000000004001000000000000020084000000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
