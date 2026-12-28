import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b7)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da334658c5)) (.fork (leaf 0x102175) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1576a7290)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15deb4566)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61742d84b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e61dc39863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x85))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c63857)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15aeae292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x153876)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1181f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15369f28e)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631461883)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16fed829e)) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x160eba296)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x188f0a2ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bf)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x164ec2582)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc33857) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1596ab292)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c437831) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x152874)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4781f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021e434839) (leaf 0x124898))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15eeb656a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232463889)) (.fork (leaf 0xf61cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x185703604)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21a433849) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x4f01e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623c45883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1dc33857) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15ceb2294)) (leaf 0x1722d459895)) (.fork (leaf 0xf21642a849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c698cb)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578ab) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1488e0)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c631c61883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x172ede2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x161ebc296)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d439855) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18c7112ae)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14585a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xea1742c855) (leaf 0x2023fc7e881))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x13224444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1646c1580)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x149862)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x101163) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 51 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1181df)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2d853) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x184f022aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa1742a845) (leaf 0x87))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc33837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c17b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1546a128e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1616bb296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1578fe)) (leaf 0x17a2d45689d)) (.fork (leaf 0x102169) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220438841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19226444809) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac556)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63746d89b)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c434851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd219c23827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15269d28e)) (leaf 0x1822c456891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14f8ee)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842c821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14b8e6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1e61ec39833) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 46 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa15422815) (leaf 0x5a034))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15626c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15d6b3564)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2e85b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x173ee02a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1626bd296)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2b3)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba1642a845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3646b857)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14c8e8)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x157ea8290)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e2444788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15e6b5294)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19231c62889)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1558fa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1642a815) (leaf 0x7))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d8ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15b6af292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1538f6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x104a07) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x153ea028e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1706d929e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x160eba572)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x15787e)) (leaf 0x1822f45689d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x15226444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x63e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1656c3298)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x159eac292)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c6585b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(finish h)⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14f86e)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842e851) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14b866)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec39853) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x5602c))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15d6b3294)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642a849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1548f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x155ea4290)) (leaf 0x16e2d459833)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1736df2a0)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x161ebc576)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18ff1862e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0x15224444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x164ec2298)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0x122814))) (.fork (.fork (leaf 0x10114b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1498e2)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x108a0f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1776e75cc)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x103163) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x118a2f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10aa13) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x15eeb6294)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x4e01c))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x19623445883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1686c9590)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1cc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14a8e4)) (leaf 0x1722d4598a5)) (.fork (leaf 0x1b21842c855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc5588f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x148860)) (leaf 0x16e2d459893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1616bb574)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220430841) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea1642a815) (leaf 0x5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x1922a444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15a6ad292)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17aeee2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x152e9e28e)) (leaf 0x1e22c456891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18e31461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16f6d729e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1606b9296)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232462889)) (.fork (leaf 0xe618c29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1887092ac)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043e861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15deb4294)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x181efc2a8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x151872)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1626bd578)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da344668cb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b5)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c04a8b9d18490cc660d863310261f3a197cc1f1782222a192c19f09a90c8e4228321973a2e1218fc443087e070a18ecb97168a2fe218dcc210b82096c0f482ba86331c2c60b431595322a7461a430f94460c3a189ca8114f230d2188c30313ee0c3e51381c4861b0dbc0df4095812a21c2185c0a704f50c260a9815503850c1e4e189c703810c161fa83f3037d0a1660f828518e60a02181cc2513e6068c4fb430187d60fa40df42ff87820f1c0e142fda1f6442a123c2471e690bee1238f3285e7091c79842ef848e3cba176c2471e5907fe0ff8e4485cf07fc72142e583fe3902171c1ff1c7d0b7e0ff8e3c8427084c71b42dd842638d2167c2131c650ac61098e30855f084c7174217842e3862153c2171c2d0a9610b8e148543085c709429f842e384214dc00b1c110a661188db0852b08c46d7428d846236b2145c2311b5509de0a08d8e843f087c6bf4275843e35f2110c2211ae108ce1108d6e842b358411982151aa509ce1198d4e84e3303c19841a59826069204dcc0f013509be5ce868310f509b660c80ad04d3127c0a2426786d6146a132c3f1037d098e611853506960eca130c80f0eee1f3212fc1cd0cf62734337424d82923062125cf491e9609261a68c22848f3ca40008f2a8483226444d889d113e07144db89bb186900ae60c81450056052a11bc1cd1396278c61282238126023210ecd871b12086e3428c1c842f38340ed8e0e842738ac71681a18f26307c0d08c28840b386c6368e1c8407391c72481d583aa1eb460d41ff9c7207b471d40eb8d9a03ac610412f9bf237dc6e58c691b99002e0058df31bc5002e11b812f046236cc10c8da50446365410f8d85040a080c1098217043607fc0059109220e3452005c00b1a4507fe0ff8d308437086c69d4217842e3522109c2131ab1080e1018d68840b08746bb412f846208640a0821f0442371c6e48db51b6e36c46d08da31b2e36446bf8d71025e08541028d511aa635346a081431a7d04be6b08d5b025e306211bc231043205046ee8ddf1b96373411a8dc31b62368c6c78d8718a6362211acdcd1b9636d46308db6846708cc69e81c91a7d08ce1028d408463369c0ef8da8843305041118d92828308c41198219042a08146b18d651aba35446a98d4d1a82050469f4233844235ca118c21f1b01088e1118221043a35d2111c21f1b0508866b580031ad9087e6bc81cd1af5087610182191acd080e10982031aad084e10b82131a8d085e10d82171a71086e10d821d220e4414689421d8016348210dc1ff1a5d086610182151aa9080e10982031a89084e10b82131a6d085e10b8219220a440c68842198016347a10bc1ff1a59085610182051a85080e10982031a69084e109821522064404687421580163472109c1ff1a5508161018d33040a084c87f90fd1a15084e0058d18840b07fc69342038406081488090ff1a1908160058d1a840734a40ffcc131a49002e6078d1680130024658800a83ef0024657800a83eb0024656800a83e70024655800a83df0024652800a800f0024646800a800b0014622800683db0014621800683bf001462080068007001461f80068003000461e800283b7000461d8002839b000461c80028393000461b8002838b30546088c308387304c6078c2e8383304460a8c2c837f303c6098c2a837b002c60680088377002c60580088373300400541b797ae002a0dacaad001506ce554800a83632a9c00541af92ea001a0d5c973000d06a64b88006834f25bc00341a392da001a0c9c96b000d06364b4800683171e8c00341898f3e001a0c0c79d000d05fe3cb800682fb1ad4003417b8d5e001a0bcc6ad000d05de353800682eb1a9400341738cda000a0b8c667000505be32f800682cf196c00341658cb2001a0b1c657000d058630e800282bb185c00141438c26000a0a0c611000504fe003860f000904f6003860d000904ee0038607000904e60038605000904de0018603000104d60018601000104c600185ff000104b600185fd000104ae00185fb000104a600185f90001048e00485f50015047600485eb0015042600485e90015041e00485e70015041600485e50015040e2d58008820316a400440ff8b4e002207ec54f001103ee2a6800881f312ac00440f789520022079c363000903c61b0800481cb0d7c00240c986ba0012063c35b000903161ac800481870d5c00240c186aa001205fc353000902f61a8800481770c8c00040b98636000205bc319000102d6188800881670c2c00440b18612002204fc1c1000902460df8004811f06f4002408b83760012044c1b90009021e0db8004810b06d4002408383660012040c1b1000901fe0d7800480f705ec000407982f2000203bc175000101d60b9800080e703240024071818e0012037c0c5000901b605f800480d702f4002406981760012033c08b00010196044800080a7020c000404f8102000201ec07f000100ee03d8004807301dc002403780ea0012019c073000900c60388004805f01bc002402d80da0012015c06b000900a60348004804f00b4000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15f63848c168af3235c610457791a630822bac9f9184915c64fa8c24834b06840d2432780020c9a2b7c0af182a1a722b4c0af182a1a7a257c9f71849060e0ed8182883f107c612442388463092212c425184910a62148c2483df07bc2574427884e30922b2c1ed0f4915860e6808c821b043460b4117822e305a087c10f182d04460888c16822b045460b4551839200d226bc4d71851137e26f8c2889bb137461444db89b630a20f9c1f30aa1083e1078c1a8413082460d407d800601f2105c20b183508361068c1a8abf076c3b5427f84fe307a140c281183d09f613e8c1e862f001c18b42838506307a1dac3b51845156e56f8c268ab31f2c60d45578f8a306a2a9c7cd1835153e3e38c1a8a9b2b84613454b83ee2fe21dec3bd18450ece1d98c2280130024601454991b230822a3c8711839151656b8c26828f051c60c4145828a3062160c2c118410b0e1618c208a830734337453f91b6308229dc8d5184113a64688c2089c700242f142a589c613a4619428d99f226aa026c04d0c76306a110c2a5051a38046fc8df70a760a34700812f1c0630646f18de71ba208846da80eb1b6d14ee60b815b18310a361468de28a730bac16345319842234c67188d6840f081c60d452f86ee0df40df452b9852167c614819f03fd14a65358cf914e1147e73d88171cf90d6e1ad8c268a1300242de85e286bf00ec017835e8297052c60c45078a32326c28b44ad895a357a146c28d1bd5114e22990ce8a03114c86642038406362a245c48b1b3513f60e781d704c913e660f80ad05f209ea27bcc2512aa2a4c4f944f5983a227443a44f38a8214c461944e192aa27ea1e4cf9d07923e7a26ccecf11423b42269cfef14523fc2268ca8707fe29b44bd81c0899f0dfc1bc8a6c8993209412281c5000a070a263cf0f043a3c32262cedd1dbe3b3c7688ec319123aea261c88b183d130660b810f18ba0432233cbc318520d1426f43b98a7e308a17bc34b09bd0a6e29b823484ef06744868c1e846b146464b85108463305c08b8c490225087648b8c2105ee306210ccc21059a0f3a10bc25d04b606fa109c3b91845081626c8c2883ff150c233414f8392188a0a0cc19049a315c0a7411b888210f461940f59f3a0f5c7cf400b840a13040ff8213043e38a410b8277043a002c0a08219046238247058235023636dc6da8df91bee361c6c480f50dca305a08dcd8f1b460a6c6da8df71b2e046c60c429b9b62367c6d78dc51bb2378c6f7421d843a36fc14d812f1ba909de14d812f04ee37646f8800b1c1513060ec8e52840b399c73284c11caa081472b44c1843e389416e82e7054f0764728421f854e13041468df1043e09dc6ed44c19c0e0a346f58de2851b087c6eb8dd5046a088610a8dba843f085410e8dc0842b0a3426084c3043e088425682148987080c6c644c189163672256cc191ab6018c6ae44ab9e36001c78e44a99eae00147ac44a19eca0dfc7b3449ba0520e648154499984e428c5a090a088a7309c865845321910a6687581f721d90a56879800921e909de10e8dc50532122c10c8da0843b0a5410e820304ed08762458d9e8407361c60e8d89043a0cd460b41d99c8e0764723820318421ecc72441d998360764724427b84f6307a24bcc1d1736124e3be88708917365c0578d98891325ec543862b134d121e5cd8839171512161a18377064d11f660e877d183a2e6c47c887688f319f443d447790ee3072238c9f118490fb64378c1c84cb0fb413242678a6a099a236cc2305fe070c02b8350818310bc060843488cf0d2c26a445b9836074c293820888b31f2460d44579846127c22ac05d076507560ea87b31841114e5d58c1c889b1c3460b4447833a09ea216c0d701b606fa215c4bf097a06fa20ec5210a4a30ca20dc9b5137e071220ccc2512aa29fc4e58b9908290dfe1bf8c22882f30944fb8cf513f10af615e82c71916237220ac9f31849104656c8c26881f28e451f81c48817146464c851280c7018c61144098682112c218435393c20d4a202c97903810ffe4ef897914d90fee36289e114d90fe645388a318690fce29a83f2871330a429a8516804b008c1c48025006e0d4461443f79d023a5a1f9c34b077d05360a68c1887df12c41f3c5350a210f8e4fd8c2487ab14dc28843d18ce20d621e7c2bd18410f2e0c681c487831ebc3b9876a871300dc01280231846323c1c48c28877742d40f990b6876f320c15e43b19fde11147f843af85f2053a1d6c14f18310eae0e2894f13f50e9e48f824c8293306462a8148815f02bc60c43a59f823f5a1d0d03703de40e21cdd0d507350e7e44a8c1e873b308c29e83b687030e0486f439b870243721ccc4a118450e3e0d381ab13490e2e4ab8c268713308c29a83b887071b2c5384381a1b207d486d437b8a6a30a21bac85510a607021b2c9dd06c90db6362870686d3308412982ba86cb276c0e04363983e2254676888c86c3306c3e38cdf0f890d1e1a38c1e86bf067c29b82248673305c475833886bb2cfc613435b92aa2e6456c42bf857e3082188c31118490aee15d8c2086b3278442886c50cdd0d5e26d8c9309b90d5642688d886a7277c0e0435198460d3464883b6869b0eec6114347909a0cba162c2c518410cee4a489a68673305c54386cb0e0d0cde1b68367037d0cd604c868718490c361b9830c812b)) (q (ReplayFast.packedGroup 6 0x1a1a34ec68113f91a6e44e86910b1905be60b8631135219cc0b78cbb08991a6633b85408d2b10440c0854c8d27308415d8c7505811a3e60f87851136169a346c95502cf269c0b389ae87573094188830f0d020eaa345cc2512aa2ea420a46898c6a2cfc4d3468783c21442342c1e10a7a144233fc8eb0ccd13e660f859f033e13e2074cc1901d20bac0a24675984a1a04312467382de059c2be44f78a8e05e423b40dd984a2ea427b40d981b203740df46718cb22372337c27f18de0a02336c5930b422e0a335c4d5085e06840578362869f0d3c50c842e8cd3238c333c7a911b90f560e583d48ccb07a40f582648cc713a467085788cc31edc3da81c08cbf1ee4289465d839e06fa32dc49501a611aa32cc7b10f5e07020a7c62d029d195e0cd81828cab309433d8ba90c4b30944aa86248ca7309c2a6855b12a21dec0e241a78ab6069c20846518ef61642327c94b0b0d193601980390229192e25b84b1184e19265cd8b848133026410dc21b182d191e19583268c8b096412b81be8c870b3416d8578897712ec25c81be8c83089c11581c28c7f03a424a846a8c7b01040f285508907120c5498c248c772aec55e81c08c6f20e460e46279ffa3ffc1d88fe31f8a3f3a312cc2514fe1052311cc210f52238c2a4431d98421edc37084e883ef2a140fb88f70639188660b811718a2044230fcc290b3e067426a461d812e044a30dd05b20e10bbe825901f05dd18667fa900885630ac47f246179f963f9230acfcb1fbd17ae7d18fb88bc7092c7c645e19eee3e32255cf771f25128625584a08bbf3b5477545dd9daa3bc22edc3011d7d17667548ebe8baf3aa476242df85be3a5a0ecc1d91ce5131e72d8e728953076473642ed9cb639b2158c2b10bc63f32158c2750bc23eea13ac275098e3e9213ac24b09523e3a125c24b04ea0ac41768f3e8497092c7bc42758baa09d42ef8f028bab17442ee8eec8ba313242ed8ed689930c042ec8ec086030c042eb8eaa86030b7c2ea8e9885bf0abc16f8e82855f07641578e6e8447073400983010445076614f81d91cb900d6007800d0392017419b8034894f0e64551408d839a035c04982510119126640e823d09910f460e6868b07a10f060ed8abd10a60f02229c8f703ee2a3c5a28ba717f10cce49386a0813b129c04e42fd8ba20cca10ac2150bd508ce10a8de7046612646ff429f842a0a7c17e8de887770eec22944ad895a114a2f3c3bb0bcd184e25685e68c2341fc848460fa0fa4242306d07f211d182e83e908e8c13414c8344607a0a6419a302d01505f5180e7f590028c033fb480045ff9fd640022fecfc11fb117ee7cc8fae8bf33e6c7d845f785ca3e0a123cef7048d17d677c82468be73b3477045f19d963b822f7cecd1dc5002e0058e8e8bdb002c74645eb9bce0a7a10ac5eb042a36f22f5cdb91ba50a56871829485cf438414a42dda1c6439a153d0e121cd087e10f8e7684e7087c73a400b843e002c73c422184e6397a10fc5eb054e0b9c16e8221043e389a2f5c2731cc517a61398e60852b439414a4381a1ae0e02229d0c708a5179e86284528a03430c28045e5a18214021ddd09f077512b684e83ba89374264256448ba12a122a17dd02705f50bce81282f28743408c1d0849b20610e861d0903e8bc73edc2f0cfa1098f3e2c254c24b1ee90b967a382e485c73d1417142cf9e820b3a250cf3d0561092e17684a109523cec1258f4c895312a47ad44a189423da2123cf0b048d0a8678482a085173c1414544ab9e0209d2176c5df05da12ac77f84c71e2112ae2558f1e8bbf3ba42eeced30bb73af42eccea70baf3a542eace7f05bf39ac157c1d91cb10a7e6fe823283b312640ec82df055e387c6fd829e83b3076472544999bca0bf66dc8dce8407353410142999a96080a14ac2fd052a0a648784295852a43e217ec2fd09320a648774499852a43da1ddc3bb2166126485443bb877642f2256c4ad2162126485344ad877642ea245c48b215e1264852448b877642e217dc2fb093640d217dc3a120850bce179849b20650bce1d0904085df0bbc24d902e85df0e8481e42e585ca0bbc1258f5485df12a47b142e589423dc2171c2e305ca092c7a942e589523d82171c4a11edd0b3e16782e304963d42171c4a91ebd0b3e2508f6c85630ac4167824b1e9d0b3e2548f5c856312847b54247848e0ac42638f18856312ac79342a185f60a842638f16854312ac792428b85e60a2c2638f14851712ac791427585de09d42638f1284eb12ac790427384e60b941108e23059d09ce0ec8e4e846708cc17182b105423882119c1d91c99080e145848b040609d411982730959174e3bf8c1c896f12dc61445cfa1560ee485645cd957a1dd4422855e8b9730840e982188b8f30a42c982f6890b000424245c3839a0334053808c8b63073404983df011916b66148bc117860c9460f4359839a0d62130c261183510ce1b58c22871f2e6c55d8b84851b069c0d5828d071d097e21a8c93086d01c636f883f04bd01a60348071086516ae21c8c57086516a660e8879197e21da0a4c1490299032e0ef80ca89ab135461445a79126307a2d2c88f183d167643a8c1c8b2321cc60e458d9122307a2c5c7cf183510862108c248b0f00044a0458595b6309a0fac1f517c1160e00289768b0307dc2ee41138226305a2bfc707182d) (q (ReplayFast.packedGroup 6 0x83e61088410a62238c1074099808a305a018c5c10b5e16dc2b3855d0ada00c4282809918421e5420385ed0f3e0b5c38d8c22813317046108c1b0bda02643ca8497184d1e7e10587a08f3b1984274479380ae0eca16bc521184201d4107c11b047e0b5c1078045182e239460e44078a42101c04c8c2105be305c3c985310dc61e8c02286d502220b5408d478d8f1a307212bcc210d961b8c08d879d184200a431080b50162188c4868c1f04ae165c14080ad18311e760a0821d0c451e666118213077a313460c40318132170461085670ada1e543d685c1184216bc2db80310bda306c0e78c1d11ca305c0228791047e090c08d403198421e5404c879d039e1e4c613849700620b7c29886e30f311e7661087950f3a1b54298479d98361e7c3ce8c1c8f5b1eb460d85ed092e309a19ccc170c6a0ce23d6c1cf04161e823d2c90d06391e8e18f878918511e860c18c2903220c7a3cbcbc10f2d082e0c2831e806300e4018820a8dab1b2c36a8c168f3b308429886e30f391e7e60c805718451e76311821d02811e6e48686228f33305c04c8c1b008a188416a87930416090c08d479798521d7c60f4793983a061c3c94795908230723c9c5471736309a3c8c8e311d208223c7cc2100ea09dc311820a8f1b210424b47898322073c0c147238dc20d4a060c787005603040e140d581aa30620d4c9af02ce06a40e242558e46095460f47879832054c051814a848b0f6406f84910e1d08f673d8e7d047a09140e14783893e1e06056842e8eff081c04382088edf049c08f825e8edb055c0ac8c328c8f0f6c1a486468ddf03cc0e146bd9836309c3be8b430a9d18162e08b84853f04bc14f815b1bc117a610e890d0505107e612841f193a108222eca890732117453a45cf83da0712254c63b0c9d0b7e61086cb0a610a6614c8e69182e1bbc6e684a907ee1c7416f44ad8b9e12b22e9c6bd0c090bbe2e986bd05dd122e2e7848a87431af41d044a1853217a2125c6bf0941080e14c86bf0406092c7c942cf8d7e0b3a2e8c2990406174477842e38d7e0b8a2fbc6bf0bed09ce14c827284430a6411041d984060a640ec421f8532087a2f1c20305321afc2f145db8532080c2ed44c98532080c264427584060a6435f82751f711dae10182990951175614c82030ba91da610182990ba23baa3b3c29904060b7a157c29904060aba14fc29904060a7a097c299040604ba180c29904060c0476242b185321afc10182b08c27173c30943bb8b9e0eea2f3c5cf0bcd126e2e7849a8c13174c30446078ba6181a179c6bd05e50bee35e901705f51d962e9904e8ec7174c8284761982e055402281168ebf06740c1475d840e00cc106475b83aa074c60d474b984a07043a5894908291d5e0f481eb037d1d5628b8c7d0a351d4e2628ea31d591d4645a88b103891d3e08a8c4702251d362b88cf1095d1d2e4e889d303811bf654186fc8e930cd460e4747909a2f045c14745909a307a119cc251f8e0ec41194743983e167c0cf827c8e831724538473fa11a41b483a473d983618a439dc8f50a9d1ce6840871521051cde61082eb01a20b0239ac20305320abc28f83f68e67149c0e987318a26329c28a43c598420b340e982c487870f0c1e28c328e5f25ec396ca7f14d91cae29381cb0a2d1ca641c8841183e0954393c2e905891c961c085e507361c82391c83b18391c7e2788c288bdb238c60e400b853217b43918e690c721c7c005472384e6002a31cc22f1ca9174e82284b7208d0a6670d8c270ba63872101c2030dde305c31c82988d7b406c80c86bd152e305a390d0e905291c7e110821e8d83308406882f10d8114760e985350a391c7628f8e568e3730a41a587198a6a135238bc2d30d72151a0ffc1ff18511c565998b3103891c4e23d848118651c461a0843f0b55056e6fc815b1bed1c3e239846a8e1b309c3bd870b929610420a1c17102860702070c0e101be29b2384c34b092210e234dc69b183d1c1e02e8705807e1542381cc27038a194c4a881ab135d1bfe5e085a1087115f665d857c8dfb1a0c20a46518dfa32ec60e889b0ca11bf660e889b0ef611da37dcb41184d1be660d8b3f0efa0d820c9c9a90326269a193c345064d1aee35d89ae879b0f340e146f79836203c3bb8261196e162a37acb9d0b391bce40781c4842b307444e86810429164660e88ef113216a2119cfcf1fc63fe210acc1d0b22334c2ce412f842a04bc11946f1809a18d408746b9859a1ae460e46ef8532013410146ed9ef63e42137c8f504dd1bae8408b3321051ba60898031021d08be73d822f1cf91b9e7f784511fe11b962cf834b085e328c21d46dd9852081464884dc8db7417c83a46d99d4a3ab236bc34b0b2610e236ac15518311b4e17882be881f3fbc2078ff082f305f40bc84ae82f70f8c0bd84148da3093c12881be8d9b0b8415f40cb8142032a360cc21059a071c15f416d983a226c0b646bf9e6e0e2c79c46bda032120c80d46af91321aba35dccb713591ae63be8c1a8d6f0cd4341810e82db307416982cd08ee1ddc60d41699bf237dc0b4816d03851ad62af81c08d67060423b46b183aa306a357c89f18691ab67f38ffc8d570de434246a998420bc40f082ba8d4f14d428d436985d60da20b2c54f02ca154a352c89d03891a8e3d387ab03811a867568ec28d3f19ec2a046878a6e) (ReplayFast.packedGroup 6 0xc2406540c389aa030c26e452d984e1de4208432f983e1a5c428832e87d327544ec81c086cf276434b854086570fa41958367064d143e0f5800d06e6010413b44cd82ae05641528308898b3b7c2628eb91d85117653f89cb0e5e0ffc0e044478586317c15d442381ce15421c3c9cb0e5909de0df842d0aa109c660f859f088d090e0718206847f3b3c3a88ed08413306c1668208843708fc1218c32840f02a42b041cf819a033c0df40f78ec6418a018c34b0b5500a62b3855d005201d410d4029984e00c42e085670ada00a460e8c2108ba076c1a980f71836073c0c182071851086e611871a80f3239c59d854a805300c42df85c1184201e42b5855d0ace00a422e856d04362e6c60e421b984614a41cc8b8f185230743df8c1b039e1e5c1a5843880f315742b3807900ea1c6c611407996da2df403c80310ad615742b385bf0b823084014845d0ada0e1c6144079806215ac2ae85670aaa16fc2e08c210052108c22e856d13be25e41ff852914fe082c1c580791576309a03cc079183100c6211802903b6170461085550ace15742b6856b0e461b8436f821b183207044bc827714fe082c1388587184600c412b42778b7e170461086df03b61b840e08979183215ac2ae85670aaa00a410d872308ba15b453a80791576309a138c5c118421b7c0ed86e103822aec61340798b0e308c1388257034201d403c8a0d141e30a43af8277098511764208c1c86eb0ffc536897b06e9108e2e08c210846210460e44239842305c365853111ca307220fcc290a6e13721e5c4ef18510e7637086df03810e1e2948399070e073c60d87bf18390e1e0ed8c2103061d7c0d0820704ee307c0e084c3015e1a5c21a4385828a31740a3437b83ba195a1aaca8914fe10921a3cc210dc203da018c27112b225840d0807500f230a401887970ebe14d413b8c1f0f660d1c42680c90d22169c0e18003038a226c60e4317909a0bf65e08b8e84e3095c3e0837a84af09242d5421b8dc2076c36f81c10d96305c1c589490415083e19e81c2841730942148c51084503de096812901ee3082103cc2104ee0c7205ac061073900ee05a8c26805b02b421a4029807600b42df8029184a272c0ed872f038230944e58c1d0caa309a0a4c0570291063e47286830afd061e3a4821a8117306c293808a82471c5400181c281ff1e9461040f791c619642bb40b58b0a33542a640b38006112c0e1408b8096081a01dc979005a16fc0148c25139629fc536402d8116170461086e103b61b7c0e08029184a272c2d785b70ace1574614802d016a09dc60e8841173a188c60d8527184e1bec4bc8a7f129219d431d870d024500b661086cb182e02d460e8c21108230a403a8079032209dc3118c1b016603cc07f84cd03861d7402282d50f1e090c016803b186603dc1da412382ce1c0a05ac71b184502ce2e38c228133066c26a408b985214d46114031985206440c1808b040900a62e085af0b6e159c2ae856d0062083c04c850b031e308437081db0dbe07043658c170e4625e401480750f2a1b540c3812304161b8c36580b501661174374420b983a210410582d504ae306a105cc210daa1d743cf862300660bf20c3c11b0a5a308a014cc210306082c61086e103b61b7c0e0897918321b8c36587230daa00a461081db0e461b8436f81c112f2000c60c86cb182e09c40ed81c1183a061c16d8841184e18ec4a584a9173613dc23b858503160f2a138cc1b183a2104282862280531e7c3b086e90052306c22e87a90f4605241268c1f043a0d52105c20b18360c7c60e8089108217a20c7c0990a16083c2e085af0b6e159c2b68271183a308442087bf183614c44728c17008a063a138cc2104e2307461085310f7e23a460d87a10f850bf610e831681671b5437180b501661e7c014824c84e3210460e418f9842306c3de8c1d10821e442984099841e00c42df85c10b5e16dc2aa85670aba15b43d6850f0f5a02641b58c2281331eb404c8c1b031e0c7c21f81db18421f2c39186cb0dc61b8436f86d51832076c0e08c1706fe005c0078c27167e252c25482490f9204540268029006e269c53f841f04e20bf41c38385093e0ed23e5c09918361efc60e47c9951211744d78c2300ae0f5c1da47a391c63072327cabb0c9d09fe60f828318aa09fa2f4cc210bd2188a0c7cc1d184221040c787a30c4502663d6837f183a0264610884111ca0b7a04cc7c90f7a308442081db0132305c0228c2110821e3c614409981321c8c37086df184e0704254824909a91f2610581830f291f1e36587c5950e29b23e1c20b0305193e4bc864e8f83258426a47bf9842210447185308f7b08fc121811a813330843d1857911ca02643c847ad8f5a01e428b47ad9842306428b81cf183614143d6884118391eb63118c1c8f4301e403a875d041a020418f4505843a24343d0420f806217042d785b70ace15742b68505041d1e8e10e890d18321e863d68c1e841f30741078c1b1842076c37d8c2717361df43d187a08f67258426f47a38dc21b7c385cc27038218ec38547a19842210447185308f371e6c610418f9842063c3cd8c1e8f2b0c7c0c88c28841f1e842908c1d0f46308403a811b041e1b2c3718c170f2a30623d0c20b0f411eb6056827a8f471c6c611479f8d961b8c36a81168f2b0b543b04407833630a216bc21d0b4d)))) (q (q (ReplayFast.packedGroup 6 0x10c01a427590fa1fcc06a8f8904e91c9643f85e70e49222e1e581df0e2922260d0871a910f1dd43e945dd8bba0a2a442cb9b0f651fde0688c1889c72e2468387f6893b1274271419192aa15ba0c2c191030a060a440c9cb0f891d162cf874490ff30a486885a121a5131676484c48d67106c611853506f20d2c24883bc816b02d4611418b83161aca149c8a10526307a43ece9104aa3a4a32ecc1f1d763b1c3a945df81ee41e20ebc1d70cb902ae2ef824a811b02ac1ef808c90f3308417580eb0d2518563648a8712f629ba177c61505dd21de21b8c5b087121d6767828f1da121ce17581d3059a03442e082c690e30bac06883c4855f035460c8de302b60aba437c6fb0a2921ae611849f00c2308c29e836b076521a61bf86851845207e43480d59b6a36dc06a8c188fd73abc761881e84ab09543f58c208fe302b43f8483f81de3e52238cc2515221a0c238483d907a20fc0e04869825e378a2b7cc2514fe0f8a25dc1d3036f149c28a4099985212ec1a5809882ef05dc44081b70ade2f3c1998bd08b9f112c51c85ce90cb305c0aa80448f03167c3c048638696167c3c1485f8886028c12f485d98422394298485b984221042984859815a214a42bc28b1db23bba42ac3db037d214e2178c9d0861109e2138b828e230c7c38884350146070a428cc250d062142145c6bf0515092e35f824a85431afc15045f58d7e17d2123c6bf048d178e35f85e284eb1afc13a4851984a2e7420a442799d22e32196cc2503860c7c196842690930954302484384e2093c60f45cf8b9e070a03fc08100fe083241dcc2105d20aea2c0cc290696171c04284d48af715ec2c046fd983202b437e4045982e011431048378f1617321f0c3e1139e3092418c4b10a2d01962ad81a703160712027c04f00ca10ba036c43900da10ba417c5930b422e2a190c9cb064120b62698fda8db33b7426284d90db120ae60c806102810b5e15f83b705ad20a64268bbb17110f2e1e5871f03851d463a88c1c9047149c0e98512903f3b6c75185d88cbf1ea4402865e82471c7c091480b90661e6a404c1a1065d03d67ce8f9f01ea0f321dcc6a718ee0fba031c80b1012018c1dc83b28b17162c65b855290231ddc60e4547983a19ec4238546862b204440a831482470f2c091481b983e0bac140808304f5206661487190a6a203604284de900f034460c47f185d609ea38cc719185104c609581310f4e1dcc3c587f0900b149c60d480380de0a022d2c0af0b49200605083ac8427308c1de8c4d04251ffe422884703811fee7ce841b1f3d15963bb889b101e15923fccc230a8601841d943259852150c19247f78fb22e0a35fcefd05b63bea10fc6bf043e1fd4738421f843e3a223face7b1cfa320473447f39f6a3ecc1f089cf18491fc631d86b4864b30a42ca83248d4f12c4353463d83ae18f23f6c1cf0019156e613858519e6156a3f5c84318391f9e33c85408fcb306424a802a8fbf395c2638c1b1d0a3a1c1178e6905d91f7661080df059a0ede61083b7057d0da61b48c208fb71d941a98a6a80c7018c60c47d987c2272c61247d793ca1042076c4b3096a03b2355c9cb0d551f5661083cf18c60b0a355cb990ec517ce2e486aa8bdf17cc2f78ecf1da23b1c75d8c891d711f4e6138b9b08211f3e53f89cb14ed1f3660e8b9b09ed1f2e12987368ec72e146768b8c8e4f30840f087268c131c1c2bb46079f3a26f47cf42bd857a15da17dc2fb0c110b3e17d860685170a2c167427384e63a2235fc21f1d1518263b1860885cb1d8c83242e385c61afc1728f848f470b8c7c040ef85c63dfa076c0ed01dd1e2606a8c188ecb035460c42db8eca307447e82db182d1d9660d88f918391c1e06a8c18864f0054193430782620c1a065c01f019512a609a84a88d7b127c60c46b995221e8a328c9c50ec9191e29386bc85a721041c74133830a1e22092c2cd05a61ae42a940238266008c09286208c7b033c38344b9859a0b4c35c854e86e7194460e434f8b420d3a111c3730c7900360068222865712e4195436f86de12cc323464f93be193a223c44718410dee25a837a8e9b1d3461246638cc6308204dc1870135131e25084c686b319e434b83588c3b187460b47c9803a006418f478f8f1e307a0a3cc19029a318c0a347c5973a2e223e1cbc117111f0625984b5037d1ece4208b848f5b24343d2c66111b91e8e34187a192aa2ea44fe467f8d962434426867e8f3f12c46144797896630a23cacc1d0d0623d424b42f3a0220bca193c4bb064d1e463c5879081df03bc0df47918eea157a3c7c2eb05091d965ce82fd90720bf2086c11518be04321f6cc1d07da151a075c0e301ce06fa06ac0d501d6305a2e9c5d30c0d1d76157876707ee08bc73443ad9832052c62683ac8e9f3fe41d0c765201a0e823a4cb2921051cfe53f84ce8cdf19bc60f46f390261bca39dc05d06991c8629b8c2882bf37e46fb815f1831186682a905f20f6184430983810e420e6c2f2873f09350bbe30c82ee880b25ec202472d984213a466485488b1b163466c85a48dfb3064175814a8dd31b1433b883706cd1a7e3a78c16860f0c1c34f43ed99ca0fb2371cc1f1d7213647618ed88d9f306c31a873a8caf30a429b84db1926107a14fcc171b9a0a7a2f4c6cf0f89161e53a8ccb14d5159e37e8c248a97309c5cd854c8197) (ReplayFast.packedGroup 6 0x1df41ad47c390820c8202cc05907a60efa3b9cc27167e1dcc55e835a89db21343e1441f9852067c20f430b85f20c2a273c4ed09ce30ca3e7c4050f9d1f1642087c48d3b270434e4287850e0f0a47cc1e10a9115d660b868306710eae20281a8861f1bec28d41e587560c3c2ba41dd83ca07722c0cc290b26160247bcc1900c20be414748f382b207ba478d09309351fb60ca82248e931d248404689880a1a222f5c7ed0bd5163e61485930e3512762c7849c836f072c0db483d8e2a171a2bbc8e3107a15da477c4c70a3e228a04ccc290b260262400cc1902a62002062cb430a3502f605e80c504250a3e60c849f051d07760ee81be88d7124423545d79d463ab42eb8c1c8c130ae430448ed8d9615da447ced9054111e644e847885cf04ec3bd82e68d8f305c363888e91bf207c46f42af982e3734157447199f611c2474cfab0bf9239e05584d91839238660e85db09b202aa46fc4c7114508261048c1a91b71bec29388d992aa269a46bca6109d123562e5825b04ba0c32469c90d05b61522468c0f503be1fea186c30d10451b8e75686e280132a745e4891d00110b76054825e852b0b7414a46b5842e207229fcc2111ca1b2c29f45dd983e243441986b4894f07ec3af428b8bba129c14548cf85420b8a425c681109505ee0bd81a907c52076068881c9193232461447dd9842074c3ee41ed83da1fea464c535184515ee12c85c285b30b642bd46b5983e1e1444d88c88d3b289c34e454d83120712208c6610d690e7e662839e83031bec293854d082206040d444898df6149c24448cd842e0b3416345d78bae17420a6cc19019a0532173c8330d4a21ea153c2a705cd229e610884111ca0b7a29fcc211066243429f44838d3e120c45348c9873e331434748918dc62252447cc17152218ac0c7488d825e378a40ec2cd038e207243fc12f05d9045e7d586f4822303cc19e843081bb045c0888621030e0372439c6df073a198441b414d8152053203ec05700f9213e7f48ffc904b12ac44987ed9f121782361ca7f0ade15d665f85748c331b0c4124499893239ea2fad0810246420a181ce7b060639f2172c2e50c310266009800f013104de00980150fd904c609b884f0261143e008800f0a1d0b8e2fa82e2848f091c17145f78bea17da1c0c2470bed0b761c082dc854f0e0415345fd911a17f2407c88d1fa91bd64468fd284e709cc448421f843e2242150cef5054116c6743888e8b4316846144335983a15842d883350dea3092405c8c9184115e62bc8c20882b105461242238446306a3e5c80f18491d763ae8c16881f1d94207476984a621ca2a8c7cb18410c1e09483068197007406544a9825a12a2020c0cf00810d5e2a88c2483a3202c610414586ae30a2099c4b50265010e0e8804281d30514074887e829330640aa814885070b6c166857684971da4125427b921a20cc46e406b84f601ac14148c9921a20cc27448bf9db217722e8c8bf0fd50a2e2e8828a831f063c60b48c58d8a1b240e048c38eda18821fbc3f70bad2306432831e8fbf1f7c44748939f52224a45fc4a71db122f612a883909f122ee057825e91730d040e143f5893e0fd2021c0e70085207617882c683db07b407a44a789b23aea1c2c0af073d0a3e1c28c1883730a3c40e402d892a00b20dac1b50372129a2bfc2e520f1058e0b1857e885b30842168218889f3e4445744499fde3fc4224844f186522de77982a0916b42041e590828af320cc472857891473a144474327866e0c9a1fac3f5114522c605184510861126624c8e7c864f0c1419381be915f3e9c449420980960822456c2ed07ed22ae1cc846314e9229e026804b134d086e7f78ff10fe6113c224821a914702a421748a187ee3aba2e7c3f70bb114067f78ff10dce173a1cdc5010735227e7be8f908b9f28fc2e748999fc6225e7d388931f9d10565cc841490b7239442d48959dde0a2a377c3f71d5e3b0a21cc43900da1bba445c0ad103517562ea824a901f25545cc817a8ef3420444590828447203c3bc855880b7016c06782228bcb17940df4041808200d21c2c0ad070921fe10e84e88bc7178c13a85eb07923dca43ec5e10bd5212e513874c8fe30e1460c47b3973a1eca249cc1d1752124a149cecf05263b42058c2bb01620f3a3c5c7f1183d157e3c5855e904b212c41243ed8efa0fb222ccc1b102618bc22c440f8d960da460c43199cd2103a0b1c1630631209634b87e6881f1dac20745518d06154240ec29303851fce37381c30b473fbc2258ff0881f0fdc38e873481673fbc7f886e70166103a20ac95508290c0e40e8825038905e62d185951719014618181790389009601280508ebb1b24315857e8d9b308416486cc8bcb0c14242429f8bca0e6a06ac0d5053d1cd643e80d50eb9186643f86188533035443e82988d7f21f406a87348bd71fcc2f5420390fa035435f82028ba3035443e85d08bfb1fcc2fe43a58fe60e920ecc0d503b1178e06a887d0bc5176e06a887d0bb5132606a887d09911dae06a876a8bab035443e85d48ed3035443e87688ecf035443e8766825f035409743f790fa0fda180c87d01aa0c02005c87d00163a7c75b42b18fe621f406a86bf05610e0643f8380873721fc1cd48938fe63ef2448c87d1d39223e43e8e9a911b1fcc7df455195221a2a028c0510aa11a9644d86a48087)) (q (ReplayFast.packedGroup 6 0x309406e80150ad615742b6849f017203e40078291017a10ec1a58c28804b30640128ca9185214d42e380c90b020d2c5ce80fb13ae03741c5856b0aba16bc2db849f099a04dc051843b1452110c2b74137893e005401481c301f2015c0a640fb81ba00542b5855d1832127c614834b07ea01b401480f98a5e241206ec5c1114e305a05bc53d06d61caa012c025016e29fc61240b7804a2a242b5855514fe10a42e088a7088600a460b80251512308c00a856b0aaa1084049852f037e18f460c4025984615ac2aa855d0ada170405b89cb13ae277c6128c19093e10d401488a7182e082c05c852f004902de60c85c1114e305c2e080b7184603e4267863d184e00540e7802903b62e6c2df8a71073229b42e08c21108215ac2ae897b080a195421a80dd12aa19ec41a89fc81bb15ac2aa80bd041502de4538c2301f2133c31e8c270b82308442080150ad632a405b8c290a6a03ec40584e9183e0874400802904b206fa05bc5c11842210429882db0b7e133c31e8a71073229b400a856b12f202dc63b85c1184200542b5855d0ada32a46718661039a19540df802902a610d406e81fd1852060c3af8808816f202c2748c1f043a096440080b681f71ee428b40f9984e170461086cb182e306461181370c7a005407c81bf0052077c0ed839d03ae1b7c370863b06520d544a68b9b0a4e1bec2a5870d080a12a40c680fa86ab32a44648516865300542b58555184a02f410540fb8d1a071207cc5c1184230643658c170eca15ac2b68c27173603ec07c81870c4904de2e08c210b7e30643658c170eca308c2b5856d06fe29d4194813718460df460c8015052104de09b86df0dc221040ed839d184e12a4506832e826f14bc09b8561184a061c5ce8625184d0cbe5cd863b171d0ca6611837d183200541488c2306fe22ac2b5855d085e0d2c6144291814602a405b42899082238c24b40fb815204da07cc0a90ac102f62b680b9088602da012c0150ada17044538c170172075c61088410aba16bc2db8443088200a40e781bf039200fc012831f017a1b7c298845105b6148446140bd982e30844208661017a1414311854905b618843bf85210ed902f60d08411184d02e60548136816f00a40df4015995202dc00b8011002a179461140b78b82308460e8841017a3094000856b0aaa15742df85af0b6e32a41c580b701720ca46138b9b01f2307405e8c25065202e405b85c10aba32a42c28c2281f30a2400e80f90dc21b2c3b2839d0dbe121460b8c19157a1dd4184869f080611ec2d589d7062e30a42068c1f121e139a07ccc250886308c610842506aa30642d589d714da30a438c897b0a6a229c0d084df0426305c07c80fb0822032c1978c1e85130ca405c80b71832308c24f8c29103214d43c981c28197032c14482911865104642081c10c761dd42084585983230a440c8535114e305c04b81c300ae127c1d94485984e1b841ce86df0c761dd42c244519842210429887bf05b61dfa206c2050342104205ec485017202dc1c589cb0ad6157465480bd183216ac20680c7183a1b0c2288c23093e308c61488190a6a098c0e1802f0f3102f62e08c210b7e29fc4e58485017202dc1c5856b0aba32a46118c1918521c6440c8535017a2444000839d03421ed4613839d0b9a3072488ca71093e0ecc02b8a030386028c21d840d0d863072487c289019520d65cc89ff140227ac5c785410c7512162b5848518450cbe486832e831713dc0c581c487af32541da424187ae26c41204485897a12122afc8350abd1b66756865d1d921b6221ac01d0032028c18f843487db307447a83ec87b70f6c1a485aa921717045c447818b3e10ea132c2650f0123fe25b882e91db207c2508e7111463abc18085d11839036625a84b301b10d6e37d835a8e4b126c392468b93962e122e1cc1b0f521bda12cc2590b8630740c380930d1523761ea8c2885171324145483d8bae0a82125cebb049520ee60c8de302b61daa1a6cc23076a32641a647d7984a273432a423d847a147c60d47c3813e021413e4637909a2e0a10cc2551082086228ec255107618dc60f40818102023c13e41f98a4e147201dcc1d007612dc3e184b1185100ee0fc837906d60dfc29e8387139600ec47f452d8b260d2c1fa852e87af1abc4d9824083572cfc46c403b98520e6460c80610dc21b7c53f8c270ee62e644aa8b3f0c761a341ce803b0a5a1aec32781ab038a09240ef83b5017e065438f84da879b127c131424d973218ec5c240b59832093405a8308817f0f5c1e640b5817e02d2048c091010a089205fc0bf0765151e47588ec83f3309c60e88e30efa2ea441e878d0a8e242c25b8abb0cb2309c59f8c27183a20f442088e30f1a2ea43be85471832018429e87d70c7630a446e81f90fc6154a46ec6e111b9242e4208c2717521df459f87d78fae2e1241ec7a9107a12c4614483d984e2cfc60e883d1066307c60c82f900c20a3c2ba483d983a238c6138ba90efa13dc60c80610a7a25542a28c29121615240fc8165107907e610e81cb0a2e07e4112890d033e307a485c5c10d0924261d285fe915322a40e249078396190411249058c7a06fa481c67b09252406471877d0aa523fe1bf8a7f14e91dde4098558835325545cc88d9035218b431d852c8b530cfc0e14189983a1ddc2a981890b5123f661388fb967e) (q (ReplayFast.packedGroup 6 0x1964275cb3f0efa1b3a26ecc1b0f5e109226dc6350a9d13361b5865e8743306c47186f885cb0bcc1d082fb05c9127626684e509d61db2241c4bf0d621442208c77d0af50d1e4ef89e1184219641a34185830a02aa149c64b18510616149818487b733842ab4389896e0e221b2c01f00490d2661485350962171a18bc3dd063e10ea136c21d121a09b460f4257803e0084611836b05fe0cfc29a821284930dfc28b8535184506ae31681aa847f306c31a86f8830b136411f8c1f000621d40e1414f825210140a741598a5e1a1208ec52f0a21042608e810909e61272093c253183a3a8c37140bb983a2e74341859c801b1b8400640238c762212006c023001a275c36f8c270c76221460e400d8d96003460b8769183102561b28316801b1b8436f86cb1846232c4638095183e309c09385c1182e30640e98c290962309c08f8707118e008c04a851b059a0e7420283e90002252c2b682c70176305c049800d0242120c31040bb817603e2093c7911839047e37d840a817730740ed83e9183e2f0419740958dbe1b8431d8c26804730a43118c19184e008c00084b3069202542c9859f183e14e460e409587b60c7c04a88731839025660f82eb015a065c3e182048047061404a86cb182e0b3460c86230e0e074c011831f01761c1401f876f0c4102ee3118023063e06146138c19017600c46114023984e136c0c28c27012a1b2c60b82cd18321b8436f870703a61c1401f80230c42055c0ac8127023e097c22082490b42164c2cc859f083a307c31d877f0c6e04c41a9424983a6214c12482570b7a0acc20e881b0efe193c20844db98321b8436f863b09f606fc0ed81330e4615b205dcc190dc21b7c2d085930b3e307c31d84fb017618da208c1310381095e0e98411194e14cc12b441183a61454251841c84af10742894185984e1b8436f83e107ba18ec4428c1c812b025461340bb837e076c1a94095812a306437086df118e074c31d8257017630643658c170a36308a05dc185000202ec28c85c1056630745cd8539082220bc27f4185983213ec0df81d3118e306436f86e10c76188c0ed84b50e460e74336856d0c9e061426d8249063e13745c244ff83421e2a27dc6cb182e0f7c0468243183a307c12e853889bb0f742d542578a6a308a04acc2704ae30643658c1709fe13ec26e87690b26307c60e88730c9e092404a44dd89ba307429cc6e10dbe18ec43989df1109137660f82eb015a167c0cb87c309b9095e60c81d30d96305c28182cd0c461c1c18f85390c460c7c6138257183114e660f808d0b3e14e41ed824f01f2308a12bc6e10dbe231c31d8c1d173621cc417864f13be095c312c3dd170915b610b856c8c471c1c3658c17059a1b54022461f93a2093230ec63b173614ea0a0c4730049015602a814081732cfc05c44a38946142230cccf3135918264e5824c8bdb308c24f834b0ff1179653f88d88ba30de41dc4115982e044c08a804d097117363ff864a817302e461345b787420ec47fc45a787b21c3a0a7c7b1029d16363b288c7058916161a5849f087515ee60d86590a9d15de25a85108adf0be40308224804b305c1848025038515b64428c1c80bf017c382456b98520d2c30f4319903e0c622b0c6bf0e6a306a2aec34b086115562588c288a970b6c47283ce84e709cc73d821f0442395c72a8c7f1cf90a2e1458c1c83cb0794612448191a6308213fc76711d9027e6148c1f032e09fc04f86dc826f1d9c09b41898312306a173c13f05cd0a062f68280886b275c3ec89cb086a30921e6c3cd18450b6624082d88a8f212c61241918322309229dcb8b1a022e12201c58d183d0fae2018c2085130fac144439f983e0e7c2d3451b86fa18f2282c9c70c3113d647787de847b008400e823c8863167c21844ed93c21a62273c04d021d136e5cd8c1c89ab0de461143bd8d863092017c3bd005e0eca25fc51118ee146a25ecb85185212dc1f3431986320732254cd07170512363ab8510840f0dfc10344859846072c1bf853d0a210e361c683bc88a30b6c47582c0888730a426f8c7309b510b661085c90fb910a64208b9b17150dce60e8b9b06e510362068c1c884b306c3b886ce8843054c30e440d8cfa13d212cc2591851100e29d8ce709d1090e049824287af308c2a1806107ae1fe2104cc1b0a4e08221c5c399092214a21a3cc2110820d1c2bb435593ae13b46838746866b2e6c5c3432997321a2a148cc1d108230743be88e30f990a26049857a8503061c3c64259867e0c9200bc9031839004600b8011060a165c217420b9686309a103c6fb0a2507f6451851f0fbd077e0e987b91841073e25e84bf0ae610b20e6ce691836395428f88ac818f14bc1f74095901a1352041c863183d00a660c8159091a052a00acc190b82308400a8841183900562e08c21002a306c3d48547182e308c2b5855d0ada32a424f8c1d11c60d1c0e887bf039a182460f86df043a1414056814910020a04014808303860cf421d80c7087e081c19a8c25030e02544338a7f0ee21d2a072cc2906962062063cc230a5e127c19e80c701ca1cec2f241cd9842210431141a98ba2307209bc8ed112903ee6128a7f184e2e6459f81910f9606a206ecc1f015a19ba064c2891839005600a8c1c817b070c17f833f0425005600a8c2281731df43e94025812e1a7a00acc19004a) (ReplayFast.packedGroup 6 0x87c7728dcd0f361c1c39581fd016d03260208ee51cae088410f800b1d463ac42f78247116e1b643ef881e8083010460c40b7848e1d1c45b4065859a16aa020c0c900ca010406a84b7016e308a06ac0d50dc21b7c31d8c2681ab08dc06488e310821ea403286690fc6162c3be8c2681930194020810f0942087c77383db048e22dc250821f096e3a8c75886d909ea395405b8c2280cb08dc08784a11cd209cc0a98e6904e603242e48c7d008208dc0ad82b31bc604bc25084df0e1a019429380d505321cec4678de3025e128426f85d682a73b9c1ed8247116e137c7598ea30db1043e0978de281ab12dc33f810f13ae0352087c4b701aa1f64087849f1845043e60f80d10182167c61440d58f8e092461440659cd209cc09784a109be1c3428f8e5500c9032602080c9096e078411a853d1845032611b80c91cd209cc02084b7046e034416681d3043203543d488e31bc604bc25084df0e1a3acc21f82e3107a0a64365867f057a307c1278251061903560e982cd1cd209cc0688ee7076e0f6c12388b707263a8c75840c99cd209cc28f815b1caa088426f870d0192378c0978065839a1cec75782e305421fac0d48ebb0e460c02020c237184e010403280c9021e03440f082f10d820afc72a82db09ea08fc06a410f89be010403286991dce03441108e55059a074c1ed83b7048e22dc11d839281931a64773870d1d66091c45b8ea30db1019611b8c27167e2e6c3be87a911c60194098827b0dc21b7c3854065846e378c09784a1043e307c75d872b00ca074c0f084df021d0196175823711c621040208c2717361df406880c9052211dc0c380650f522cfc25c899b0171019616382530652309423f877d167e1ea447186f109f6204c032410f839a3acc32e87eb119d010611b8c27167e2e6c3be80d118fa17043a587d91396277c4f08c250d4611fc3a88b8b0b420104471829d05660a042a78119021e054c0aa867f0c460cb2020cee70ea608dc6138b9b0b8231f43a589df13c21a8c3a88b8b1396309406882eb008209c44418c2908fa0dbc36882c484e331f40208c2717361d2c05689cb184a02341758c2906de09c40df47539bc604bc250821f07b6091c45b83931d463ac23a8cb3f01a2095441c88410ffe307c31682eb09720b123a5c5c101a218143b1888504aa307c75d8ee705d60f147518e550442087c1ed8eb1103e091c76384f50ea622da2b2c8b7048d01060208c22846f08dc3ef8564846f08dc7738e570442087c3868eb3048e22dc75186d88e8f3acc32e4237984630a460d8043108208da3a2c12f09411cee7598eaf09890e4e60f8eb909b20e4a39ac153012e046211bc52703a60dac01387330a6a0acc28b87c10c9602a411b472b801617bc7518eb08e4719fc6e6470d80163acc2f747079832378c0ad81d88e0b1f0461443db801617bc11dcea31d6108e61ed8c1a8437086c11c823b089113262cf8c288497132412546e3950e1b2c289458b8b16306a36ac983132e29d2125c8e70495030660f8c19015a0bac31180c08d9f306406882eb1001052660c80d102911b0e25b879f0d55153e026804b0a9d05ee34a817a84e3093c13842bb8eca1b2c15d448d8b8212322f0c8931f12178235fc253114e3072358c1c50efa2e6c31d81a68d3f30a41a2832487b70f6c2ac4699843e128440f467d982e19f419c468b8342163e3cf858e831f305c365818e8afb30a43e0871a848b1724122444d8afa11322bdcc1b025a04a459f862d0af51a1616d88e305810b561b882d48cdf1c1c01384e88297306424a814a8b3704fc3a844a585d614d4252859b0a1117a61b583b88bb312dc46e43e19842172436042b587c2272c15a88768767308c1a183b28b57074c1db4437886e16ac05785a109850ece1bb83b283e307c42b744df9cd2147c31b443f9d461b621fdca8707f50c6618c85d8856b10fc61240838856214a013cc2909be0dfc013820d0fee305c15a82b90b3a307447288410bd219643ec890d0106306226fc535004e0ad415c8510887310e426f466d910e309a14ccde31832305c0ad82988ccf275c3ec8862842f0f740df8217048517e62fc8f891f29196654386cb07fe0fec3d24011893e02b41a1801085db207c1764655860a10e22bcc6cb0af118f6293851682a3054c0518150824f30847738127112918de73888a28c47222c60f45c7815e1a5c60c849f10a515960978de28ac7243433344e38b3e30a2215c5a10fb2158c27142d58b921cca0b5c5c909d1011608d831f05aa05ac02240999852150c04c43939d8e3b72076c7850ac9013e1c98f72804f03b41068c27096e30a401385a10e8a164c5c58b9b1839009e1cc8c2918460d2c027802684c7214c6124027984612d43e0852f004e098a0edce7b1cfa20844138c3481db0ae415a81db185203b42ce8c2283b7076c60b87f683b730646148c2301c6039c15c82b50f8214d408e857703b60dfc30a87da845710ac3424049983608ac024845a89ff03b42ce41b78a7a0dac0db43bf85fe0efa25dc36b097508361068c17185213fc15c82b50e0e275c5438c23099e0f9a106c0d118310226044808f0419136e26d8c1a8b3b14d41bc85108adb306c31a855688ef3074420847689ff13fc60e451394de33fc53644ff90820a4a27dc77d0fa10a4e4eb829286772a4419d44f39836))))) (q (q (q (ReplayFast.packedGroup 6 0x51440e42b9984a272c1ab4145983230a429b8c2304660d2c0a88061093e01ec1a6844d01e2051213ec27d0a56308a13ec273183630a44208485182e307c4728c190bae06da044c08904f90ad6049832c84e709cc2958c228553238c42085390ac509ce1398045057216d42de82a9184630a429b8c19046619740cd849d028909ce614827306fe17b460c4273808a172460b88e5108206dc60f42339832308c119856484d31664284414f91c6210454383ff09e61ff40a74151893e01840a84233815209a20dbc90d0cb106361ec84d50e1d0116022833911ee308a06cc00b0bde3a8c1394099831a2b8a022c04503a2307a022cc1b013201140db8c22813303648028ee5183e136475c8e57044209fc2f88f730702306c11788411fb6378c312812f11420a2c2628891116e0afc7bd82b50b620c241908c251f8e0ec41868fe71ffa026485f909305ca08cc41280ab1d46173a04ccc1b1832011461484b107aa308c04c852c8643309c60c80d9008a306c60f88410d8612141c386df0dc219c430440d9867230a40228321184a306c0e58c2307b21674248837901b21c3a190cc1f184e1b0c60d80450dc6308a167c1c3068210e20ffc0a910a501166148c190ac23b9472b82211bc604bc1ed828b072622dc7b980ef002a42fc8368c1b045e30a44208fdb0c4a22844488f7b057a16c41848321184a3f1c1d8830d1fce3ff48498c2720aa0b3c3088321184a309c6118c291736005460d8c1f1082229c022819501fe15e421483530b42192c0ff404588c630a464d834b08ca11a42d985bb1736005460f8841008a1bfc07f84288c23401417982e5184603dc11990790c221c94845908121061bac27888d1115e3e247c843219082306400a8c2913960c84613838f157a0e74611873f0bd9189615786cb10b90b6629282d889bb37344704339914e305a0dcc1b90e850a1e60b8339167e19dc26e4141850e0bfa02ccfdb028101161a58543008a016418f41418c4e05047f343099fb6180c2ff8fe707623f14186414186120c0200fc01f003a006460b80d3028104fe3ec862481933b440648ece8277008400f80f4827304e409d87fa827b04f409f87fa8e33006400d80f48e2b30a45c4864b0b42030a344c9cb0e7e12f2115c25d04550bbe6128fc707620bba03cca8500f119c66118c2907ea02642b246538b8e01c22b8c49f18310a360e2828d0ca5069e38a86528317156c0d3818a89e70d4c53643ff950e0fec1ff867083e317847e741999ce215c20c1c19903e2060a26eca87183613cc26e894b0d11136e75d84da8e1b122c26c888e8917228424546e386f21b8a383c8af060118fe2ed88be89173aec761848b05410c367bd830c89b7228438343f791420fda186c2bd0619122e75185ce88df122c60d437186e211bc31f429b89620a6a245c77d09b511ae59f846a87370e6c849848a885310a45c489e10c750f5e611834b093e0f5a2d5ce69075e1dac2d547079d860a72332cc19183e0284332430b8616307a21dc31f07b210ea22acc230a6a115237ac37f1512118453646f187263a9436c46e38a7a12fa369cf7b056908e660d86f3038a18cc11c469994da0dfc1dc8c228ccb200c1d6465d98320bc441545c39836238c2e1461f967e1c2a255cf7d095517f61ef88548bf312dc39082348583308406886d283bf30841628c7d058107560ea81df183503d607a8c228baf308c1bc85ec8b630c2416344df8492137c72b45858696167c24f8858886f02b42c243af9cd210da186c30d06133e247c840cd9832029c0308309019a0eba015cc19015a00aa1e7c2db11c60f3a19dc405067607022d5c8a10e3a09c22cdc399092229d22c6c77d184d136e60d8b3f09b515e63da883680ab30640aa805489f31d8c5c2825509f10a9607982a48493092445185b10fea0bb214ecea3183a215c14e84d91d76173a2b8c8a30c7204ba221c4b3068a1c62104cc290a6a110a043c209010e022a2b2cc230a5e17b22b0cc23069621aa27dcc25175215c227ac4050dc50fd62c9834b07e90e2e24f834b10a5098e39f838b04c502de60d8b3f016d11561a5849f08a9131e4808c1a89870a2c32e42a5854a03c44794455984614bc22a81be83eb07d45178a2b038908fe47a823e89470b6c31686f8816f18b405b426980c209a2250c6c50fcd11f660f890d098511c660e868317520fb2235c635150e26a2226c537120d04be09788a30b621fd443f44378e8a39c42d884df1cae21fa208c4111849108660d8e550a3e237a208c955175211c41ab43db84fe0a2c2f783930ac901160228c1683b31d140ec430d9f5a1bd2180cfad101d0b1e7d685fc857f1e8c2fc42bd8f463e5a077c0ef0bf10ad60778f9685433b6c150429d9db62252139c2731d610a661398eb2801709cc005421f843e3ac2145c21f1d6509fe10f800a84e315847574249903e131a123c81f094104be09784c6848b21dc21b41e78b921994235410983ce23e2082c1050211090e13f828a84770de41224237983e02b43c7421993ae0ad20fec579184107362108c1683530bd42514079974a01e205cc0b9184d04d609a861e82ef09542c6414f8256053a0a9c3df048503762d080dc821f16840bb410d821a305a06ac44d182d032609d859a816f306c471841080830104453804118422104064888d0942) (ReplayFast.packedGroup 6 0x8fc61081d30162309c60f8c170d921b1431d90931fb60ae41d88ee71ee63ae46e5824709b209041c080bb06720a2c1c988b701de378c11f87890d26306424f8c2906962e6c41c8b8b0b42214c0908df70b5622447bd82bd0b6217fc0518c2105ea0b8483690550a963a8c20683190bea02ac412805903c6401414340bb984e30a460b823f1842071c0ac84b70bb2102c1bb80bb05e2306205dc2c303f60dec05d8c1882b302c46138b9b182e307c6148839184208fc5c585a102b20bc460c41598d26306407180e70afa1f040cd815885d33e247bd883f0b620ba219dcb8b027e1bfa16ec3df05b9078e1ec870906f2110421e841d0e61071e0f181c707fd0b96614834b0a86135a0b3cc17150e18c4172836d080905160b38144817702ec61040b18162308a187cc1f0d22227420142bb83a60e7a05dc0eb05e21a4a058cc1d01620aec19d80b11396307405d8c17184e0d5c207830f18510cee2ba8c1a861f16fc2e842bb983a0aec60b823f184d0aee1878c210176305c60c82eb002a074c15d8428861f02c405d8c1d184e272c60b86bd15221a0c20a83dd0f42111443b834b185102ee60b80b1183a02ec3638c1f061e1944282863b184d0c3e54886830d7a106c61340bb983e307441c80b11396305c5488683089e306c47a8453084a194425b83590eba30a429a8015061e0dfc1bc858715322a7419d8b390d5e02ea212c0b1183a305c54886830d7a106c613439f83aa1cb219dcc1b0c6a0cec1cf8424889f308460f8c1d182e113c6138463185217142e8444f983a02c460b8a910d061af4613841b939610543d083dd1852111436b430f983618d4241830f084a0cea058cc270162106c6128c1d081d10a6543801513ae133c1f78c28881f305c00a88a7047e074c2078429150e275c34c8c2888530f7460c8863185102c66138c1d089e30842e08c17047e074c058837f07de30a2058c0b118510b962148c168163307c60b8c1d0836118c3458c2507ba113c61085c1047e074c5cd88390a6a12c42c9834b05ca14641b985250a4211a43c482bb0162306417a811b006111a660f8839182e2a1c5378a6d02de0e645b88b7d0e06214c44e85a488c72e6c4eb86e905fa04a431d444f983e305c20d8c1d11ca1b2c419801504f606dc0ea837f07de30a2221c6e909e910e619e82f2885318c40b786730c31106e60e8c17083608fc613441b8b7e174461441fd984224340fe423f847e306a1b6cc170cee0db21ffc4eb18350f5630b85b6867b0ec442743378cc2235a010c3ef1845007600e8021051902f605e8c2284330cf410c412b866e04aa1a8c21f04690aa615482f2825701741a84129825604a436484d0873f18d43d5839e82bf37e46fb815f0eb207b21e0c85706190ea60f48576873f1e9c19d437187b217241b843658d2e100a19cc24709bd0c9641c831a8643277c1c7431b93ae2f045c44309978227145c4427f9fb60ec413f42f983b20a52174c44f059d0b6647a856c859f3dec1848059050d09fe2ff827e82cb059412442a98a021ab214fc0091832308417880d106361704354825d0ae6056461140098012309a13fc5d304fd0a6e00e8364851b19043f681c282cb18e431b412f825e18e40b2404d809a155a13fc6ad0c160bcc11385df052a422c13f42878ba60bcc30585df044e422c153827f89360762139c61b211103de07b860c84e33fa47ff42699fce180a12ccfe71ffd090613f85f08017002c2f8423584fe17ba115c00b0bdd089e85f861283bb42fc2f341d9a17e0a7a0d8ca6b036229b20e5c1870a8106f61678c28834f069c61341bb8a6609a201dc03b183d019e0338c2683731b1427640b7825202da083c1bd037626e445283f9083504160838104831f16bc16c4189939a12820c1c443185104d6096813482ff0924138416583b2228a0a2c6950e0504261d28600819b162c0b2854c80cf254c5988544808b059427b8189038900ee0538067050900260048c230076033401d8c1905f2308c03080091852067c29b804510822e6c4eb8715089a028424f87f0819b30a429b819f039630642b7822705f2018428d84b1064a096434f844d019a191405080f90fe2060c1d488308077307c419804500761b8436f81b88077308c60c8009008a307c1aa803b183e20cc486804501fe14c427487ef0f6a0e7c1f4886106ce08ca01dc51b0b82051440e83770455002660d88e30efa15ec0228c230df21ea4319858b102e1f8440a87e90fc6063c01d8c250012077460c400991c601e40228c1f106607440048c2902120e7c2e084b10d5e0904352829b10d205fa0c7c18f10821b7c33441dd985212c434f819f0a7a0a240ee856e84672f0419741b99782275c197418f908218720bfc95114f61aea0a7cbb70d3505162e086b480ab305c541818e808b011402a8c29096a12cc60c80eb05e208ca02ac045184e0514471877d029e2e6c61485370fee0154613814502fe0aa202acc1f05d2067c2cf80c308ee307c60c8055015a06e20bfc6711831053e613814504e601140f08c290a6e0a1c61485370642309c0a28273008a078424282351736305c365877d167e18d433e8a87029e05bc55e83c102fe0a32143c235050d05fe0bf855a864309cc02281e11852167461142e58df6146213ec8e5036d051660d804518320bc413e87f704e6)) (q (ReplayFast.packedGroup 6 0x7ee402875483db30a42c28c1f093e0d2c19d882f063e214c40c80a90f81010e02187c10c7906de007836b0a6a127c1a58c170a4e0aec0218755071206d63e0882f03fd0626325863c82cf127c030836b077d056627281f280b30954249403785ca16241e1400f9846307460b800f047e309a007c00f183a229c60b400f983a305c0ac80370d96003c15982ad04aa309c5d481b50d1100de6138159001e308401b825300b2271460e8b9d04aa305c20886b91852059c5c481290c3a28240c44059983a016460b82b9184d016602c80379842074c0078037190e097412d80c7185100de01b8211184d00de6148c21001e00dc643825d04b6066e0e980c6806f003c12a8c1d02b206dc61089cb173a3b9c0cd8605183a309c82a80368337305c0078255183a056461081d31396309c15c86b9088a30640cd85a11101066e24f82dd033607ea0dbc159183a305c61389cb02ce0d5a0acc159183a229c60b415982b2309c60e823f182d05660ac800f190e096c12e852f03a60fbc61441b5801e096c12e852f190e0ee4614419b98520d2c0f1815f80a6214a0accc1703362a1c60e800f04aa309c5cd88a7047e30640ac89d7036a08441278251185208040b78b89064204a455e861d118a057c0dc41599832305c60e8c270336229c5cd9055184a003c12a849f041e07b41598c291dce0d2c01b8605105e04fc429805303c6127c21a8c29069614d40ac8457036d07b660e8c270336307c6148535182e229c60c823f03a62e6c612800f04aa07b42d08b8b096e12fc1bf824504fa3b9a122cc17183a309c11f819b114e074c00782551736309460c81ed0b422e2c82a8036840314bc0e985350e6204743cb87c101d601741db82010845084660e8b9b183e0c92107c585185107ee29a85770a2212cc22a41ed98520d2c24f885300a6078c29a85770a2212cc22a41e386fa06dc29741c79fb60ec4356419b8336309a0d4c21d05c2046c122419b984a06a40cd8c28835330940b38c288337003c60e8c17114e0ab4159823f04aa0c8447286cb17360de425e89e10cc209ec60c81ed183d059e61085c9183a2e6c1bc800f04aa305c29a819b02ce08fc25f84b71716168460c8c2103a614d42e486cd0352078a0dbc07b0af9066e2e48c17183a2e6c1bc800f04aa275c11f81d3097905d616e845482cf0aac0ba41339fb60bba087c19b1705039e4eb8bc109520c6a007c00f184d02c661485350ea9003e60b800f016230640878167183a23944208b9b036a039c2bc81b71852308c1a5813281cf1b2c420885d183e138c6118c1f015a0bac24f80270056039a0dacb9b10822a1c4eb812900460e0c5c48a130371059e3658a87184a10641c381c70cf22af4202410f983206d460b800f0d9602c460e88e510822e6c15c8321041e0d542bc827b1852059c3db8661092a0f641a981b907a219dc4428b89105202bc08782e7069e097c43d81c50d66111456581fa841f1b2c420885d0b920ae460f8c2306f207b461441fb9592160a0f6c8410b0a14d414984be836b305c0078c1b0c6a06d20e3c9cb06ea0ca2059c0b30d59041e7ce8f9f0c0e041c1fc88a9186906d61d08c1c801f003c60e419b9a0e2e220c9cc25173213820bac5c909fd039e24f86230cca083c429407582fe3b0a009c87d07a9003e61080b1182e309c5cd8a87001e275c0738abb00261724094863b0ffe1b140dc815f1711004e60b8c27047e039c61484b700ea004c611415f94261d02009cc2103a614d4288837706fa30643ea88790026057a073c0b1001e305c6138c2102de308c60b8c27047e30840e9807518320bac34980e301ce1f540af8c2882df275c5cd85c90c0a04a42138845108e1ffc202864f141a161a0afc5350f821464253811c80eb02c40078c271736307c192400f982e309c15c800f00b330a461185851831003e0588059184e41547738c21001e172401b8c22801f308c6108059184e307c61488391736181460c8c17047e20bc15c813f0696127c42984350152003a01bcabd183e30a460b82b917360d2c0998f891bc640148498f73183e13646e582471d7209041c0906d1072305c15c8a8707f618ec31586c9025218541c38b6b1f8e00dc59f8ac51cae420c124828b072622dc077883f074a09fc03a8116826720e44bd840506a603560dc8b890b42171a03ac30d02be05fc448403781aa307c0c9816f0d4a100c0ba8569038a0ccc3478aa50369003e6148031093e14d41a585bd0b6a074c0ac800f096a04cc2be81bd00ea015c01787bd069a140c1e9803702360b241084159893e30a429a834b08aa14bc259802f103206f202ccc23182e309c15c80591852161460c40bb8b3e0df4297819d0af9016660b8c27047e30840e980b1184e307c61480590a6a424c7738f731d72091c26c8241070202ec19c828b072622dc077906d1072305c11f8a87173641540cd84b70b3a102c08f8511200a0dfc0b7815918321f5416d8ea306e6103475687fb11220ba20cdc0b1184e307c6148c210a6a424c7738f731d72091c26c8241070202ec19c828b072622dc077834b20da20e460b823f05722e6c82a8b8b0b42306424f87d50352214c16d82c90146078c751840d03da17d48028ead11223dec15e85b1059e22bc7c48f9082b3309c55e90830e722b2456383d109121c2a02ccc17184e) (q (ReplayFast.packedGroup 6 0x1dc39a81bf0bfa0ad2019cc270efa1be459f86330315005e0ee8c1b002e077414f8b9d139601ac0268033171222f4614404d853e03440f080090a3a308c026888080d730a414f88bd00d630a445e8b9d1396242c14f8b9d1852272c27c84b70b42308c38d834b093e101c42980a90ac901ae44081e100120bc42238c290b42308c1a5849f10a602a40f185ec802f30a447a8a83053e272c45e85ed07ae0dfc00b403398520a7c0768c1f033e14dc4e582f103c21684611856f00660954422884701ba01ac0478c2300c230a40cf85c90a6e03441788a7f080a29d41cc8149016a030c0e1403383c230a460f819f0a6e15bc03085a10b6a16f414f8b9d01a20bc43258715083e127404880fd0202188401981c3012e07343e4847b0195030e28680c28203078460f819f0a6e15bc07e82f100c202442de85b5093a1684068829705960374035810103861c4c619835f0c9a123c20981ee809b018400481e105820b6c1788447185214dc60d85a11782307c1278251033e14bc2b78183184e21bc13b88170efa013200bcc270ee60e3c00b81ab0381077614f8b9d00121b0406882f1078a0784166872903ba272c48585a10c0a12dc611805398521c6c1a5849f00f6214c029856483bb272c61485371216181425b831b0b5a307c127825118460d1407c40f78bbe03dc0ee424587623f6c38381c705e60bec44b82448423174c30581c703da0bcc1088294848b3f8c3a7822a83bb07ec0ee82f8848723943d6422b8afe183c0f6822b052908de3a7857f0c1e07b4153822b83b207f482a86da842308440ec42279846127c1fa834b071a0c9a108c5df03f5083e14c822a82cb059414c419983320a620f8c3f7053905be25581f0825f04bc416816e801f003c60c4185827604f40c2420b8ad60c12101c3b1025d0806121824b1efa080a083c139027a041a0b2c24702ca0ce20ccc3af0e8a06620ffd08d077507f684688f083bb422c0ee41fba11623c20fccf7d057907b684982268373424c256417f91d209a20b7c2c704d1058e1d2826882830b1c2ff412f858e1802096c17f098904ae45084c4820b178418040e38bc23f4205dc4e7182d00762f18c228037006c00e40b78b720412039c5c100e5015605d8c288033006414d403b908e06e201ac12d016d003e01d8c29001e305c02a812b006a307c2588c2306560dac29a86bf0bd2120c6138c1b025e0bac24680e308a211bc60e412f982e229c60e4035984e003c01d80550256308c0978035185201cc60d853506d612c460b80c5183a20e447a858d0dd22e6c1b0848308f218bc31482610d6100d6614832b07ea00d2082c2f5020904be007803b0256308c6148c171842213425884cd121a1cb2095c015007503ae45c843a80ab308c02a8c25007630a40078c17183a03ac2f48c2708e2306a075c5c103f901ce25881ec80ab003c01d8055183e308417580eb185202b44218253046e165431180ad184604ac24f80730ab904ae611886307ea127c17f812b060903ae60e803b00aa30846148c25001e305c61184b10b820dac29a89c5173a07b4133848318361bec050c8f5150604ba02ac0551839004661484b118460fd400880a080ab305c6128055001e272c5ce899b0acd028629a856b08a900ee60e8c2301d605044208c1711ca0b7c15b803b001e10cc1498c290a6a309c31e85170642306c10587a90efa1cf4028406f9832307c05083ad00de0a120a0cc17114e03ac01d800f182e10cc42082931046197c613884118360c843be8051167e1cf2097cc250d06098422c8310820720e419a40ed973a20e418440eb983a305c6138c21047e308c614800f06d600ec60b87330a4e074c1c4816e80a31ffc028405984a21c9a028c8f50c3a19dc24b404f978220e40874043825e0ce201dc03b182e229c60e403b81d6013c6148c1900a203b42da85bd18fa00ec60c80511852013c0758c27001e308c1b58b99182e2a0c4e5800f0696127c02c403b9836309c6118c1f05d602b42cf8c171506272c007849f06d6218c2ae804304a200ec311810300e605041f98057038630742258683082d03b66138c23009e2e6460c80511852305c0758a831396003c1a5849f0a6a0dac25d8c1b00b3095c60e8c1f0b3e003c60b868311ea12bc02c88b10c4611b2028cc231852013c075800f0a6a0dac61380ed18fa1aac25b863d1836014460e40ed801e30a4613836b009e305c39984711835014660b8abd157623145cc8a8313961a0c428883911ea1df4563826f02c603b402841ed86d607e2075cc1703da03ac61341ed98421b2c42d8c1c81d707b460e403586d614d424f87570752145407581bf00ba00d41c883f283db306461481fb03da308a0fdcc1f0b0a308a0f6c839182e013c00786831732272c61481b707da306a0dbc36b0a4e074c39983890c09013e6118c29184a30640278c1d0b0a307c486884d182e07b433f8c1b184e2e6c0db41ed982e239416f404f809e3072021c36b0a6a010a027c00f18323094610836b185214d47738585093e0d2c1e48fc7048e3e241eb8457042600bc19c828b0de20f6c45b85fb074a309c6148c251832161460f8839001e0dac29a8b9b03da12dc0fd800f183230941b88c29200a0dac29a83c91f8e41b460b88f50efa424c82a87550a4e1bec0278361107e18bc08b877904fd) (ReplayFast.packedGroup 6 0x100a01dc8391396220409485a1049a171c01d40838146020c42f410180ea1c7437740b39852307c41c80991832308c06884b1031e0f742e081d30d16146c24f834b077202dc20583770a4206a44664099983e306c41c8099002a040447185630166309a080c099002a3dcc0038e69183e136475c800b1caa088460d851f0c6e0a6437885f707623f6c8028ee7116e03bc613906d05da1bbc42b86d3020102ce19088728133307c60d80b31072238c2b186e10dbe170c613877d167e2e6c14888730c7608e4327894b013102ce7b980071cd2307c26c8eb9001639541108c1b0a3e18dc14c86f10bee0ec47ed90051dce22dc077906d184e0bb437788570da602cc080d0551832378c0ad80fb095604140a081c70ba60bcc035822b2102420c375874f0e3e3f8c0718c2311a217aa059c0071cd239541108c1b0a3e18dc14c86f11dce22dc7b98c1f09b23ae4613823f1b9a0bb437788570da62e6c59f877d20da002c2fb80ef10720ec47ed90051d46173c05584ab020a05040e382f305f641542ef860f1832378c0ad827501c63f8c3a786db03fa07fc14a839b210e09cc84090830dd604cc03380b314fe1a3410a81c48197309453f87cb12aa2ea406580fd957a19b2043cc1f0f0a021c40340bb875e3b9c05d40fb9d72307c7348e55047e1372047c4ab02de080c04740f7967e18ec351862d0445025e3b4809681eb30a429a82f681bb14d408e40618fae018206dcc2900aa0f9a06bc6330eed032e61287d7032229fc4aa83aa819329fc33d89fc818714d4258825d04b604740cd81d50ab102fe12e825b055a047205dc857024e172c00b40b5975229fc4aa869c816730a42c9837f079a308c02e8057189a0d2429a834b09e20ea432a40978b860344175825306d21a140ea86f6812304bc7ed808b00d61c64154408f887201aa045cfdb0e0e05fc03582f3038e09647e28898810f226c0b682d680ef225c0c2816e80b307ac0f48216803b3b9c60f84d9000e3ae400b88571cd2395443f815b1836147c7e38c251ee6102c37d8ea30b9e02ac0b7833d05e6177c0fd81b9052a0e6c84386db07aa21f400e813d0ff63734379881105b1005e1d78e691836395428f887f0ddd001e6118059000e307c004842d1836005c61285f3184e12dc47d405b819221d405982f280b3308c02d8017184a309c1b58419030e1f5c15c81e100b2306c47d877306ba2aec31d838908ba050c0b08395072e306425c84c080d7174c07b405b802e309c3eb80611836308c02cc009000e307c166805900b5001e00b8c2503c2309c00385c900d617e461482d511f6306a035cc290a6e005c6128c2712aa001c06f85c9173a07844e582b9083229fc3eb8675030e018460d82cd00d601dc25b814510de0de461140778a6e17240f085070d0e236c23080ba800f001c61483d71831001e613829f185214dc8368017184a272c8028ea310722e747e280091dce3dcc15c841912aa29fc3eb86750322061c123821f06a20e0482a80611836395c166822f04921b6445b80ef00ee16f42da80e70c0a242c19086091fb62af45dd8bb112f61cbc0708a75028630641578761073206cc2f288db135a0bc40f88787166a2cec18685f5186a058c00385d301ee0bcc356821b0fe6140422489bf02b101de0048017184e1f5c0308c1b0d823062035c37f080a21bc2ec866c80c330944e58773080a03ea02fc2f30dce08da02dcc290b3e067c0f080550afa036c02f405981ae0162029c8570099005e00b8c18809f275c027404d9fb62424186821080930d8c2d08888806f23141fd84d0803703441e2824f01f1005e06882f103c20a7c0048c29184600dc60d82cd078a146c394801713ae309c073810f183e16840cf804c802f00dc60d81e101a20b343948c291846146c00b849f0696309c5cd801b096e06d200dc1e11836034400482f1078a30a429b80610d82054483683e10b0a012482a849f0b6a16f4029858900d614dc0f08c1b003603d472b8fc700123b9c14f84cb21023a8c02d406b844a195c2268229045a1c4c152404d83061b4201bc29f006e275c614806b096e02e4613894b173601dc60f804d03921732035c037184e01ac60f852b184501de5e0810280d70a7c41c80e6806f308c0308c290a6e034417881e1117a05441a5803702ce309c0ca809100ee2e6c47f82e4806f00240f08037058230a4035850d0bd901ae00481e1006e034417881df184630a42c2834b0476127c0a8829f00c214dc83680171f8e3b9c613807701ea3a8c03583cd07660ed41bf80bf08d62194460828d02ea03c403d865680ef30a429b81950122195a035cc1f09b23ae472a8221043e10841c988b71fb60ec47b9822104820e040778909200a1a8442b86d3048a3e24376405b9ee6307c26c90051d720ec47ed822104820e0410f8393116e03bc02d8909042100de1788c291846127c0dd834b01a20544030853703c20b44165806b06d6059c1f98195012200da035cc23185216141668e5504423a8c10f839306a2002477388b705c60b6c60f84d90476401475c80d105e2054414f88bd07623f6c83680171f8e3dcc07789091d46309c82a877d0f9a174c2fa80f708420bcc35083c1038d016e08b8f89107d01360cf84b709661f04368830b02f1012660d82cd01a20784043847f00b6022c1b780490096)))) (q (q (ReplayFast.packedGroup 6 0xe1c3708c190ed2008a005c005184a004c4e58c270fae002c4bc897b0ffe0932005c005184a002c0068c1b059a074c6148c230696272c53f80e114da166c60c80650dfa0bac25285b502ee127432582088027002c0028c2514fe309c3eb8955139600342e085551836074c032876501c2117410380fc801700146128019183e20e4836888117622eec4e58b9d0ec63dcc77380071cd2136475c800b0702004c53f8fc5200a309c82a800d0fae064c20c82b906422af472b845d080a050c6e68c191bc60abc53a88d9067205940ad810103662b1459d86f110ae420c0ed88b7061a1b4c47080ef0956006e04881390115006600c8c1b000a003200ccc29000a30944e585c114fe074c34c87650b96096c12e80c71845004e009906d1dce3dcc0038e69000a309407680d9070227045ce85471d763e242698a7f1f8a40146139055001a064c72b8a2304420ce417683030986122c26d80ef061a1bb408480190dd601ac179884f00ee3a8c2e74019800a309c82a8c2513822e742a380ed183e308c2698fc5200a1fec44b884f05e601ac2fa86ce802730a40028c25138229fc2e08013003201943b28698803300140068c1a802730a425885c1000a30945ce8c231382307c41c8bc10026074c0438c27023e032a009c005183600360308c26800b00ec4eb80190026003429480051082309c50a810e8033004c01d8005184e306c0fb88e30f5221044eb8321110a043c3be8abd175e162c1ce83150a510016002906d1852001c734803b0026378c1d7820f033230640ad8841041a275c7b99005184e415403c85c1001a074c3b4843f0a52307c75c85dd0bee2a6454e84d9121a2f042bc8c231f1219a434d844307de395c3fd8dcd0e7e1bd42fd80991f8e0064059888f014617d436986ed061a080c44b85d3067a182c17985df03f606e414a839b210e1b6c1ea887d1d461752002cc29003616541298c1b03ee004c47187a9108200ec4eb8c270efa2cfc01a83a10962154c00e800503ee275c5d78b6d062a1b5405c4005865e1b7c29483151846306c3d488e30efa0cc459f8b9b0b8630a460c86cf013e127c0a481c3000a0cfc11c820911660f2c0fa401d91c621044eb8bc10ac61b7c197401b8076004c60f88411782306c47185630dc21b7c4eb832f184d004e00e8c19185200ec4eb8013059a0bac0e980d1058a09543258769184e138c0878c23059a306417581d301a20b1412880650b6a16f461485350036119c0c1849d04d60eb2009c01d183200847b98ee7000e39a472a82211836147c31b820f07020a646f1887f025622dc0778ea303e21b4c17580d102b600ec6138b9b009e08fc3be8b3f1d7637342e7824b00260954422884703be128c3854013984e2cfc3be8c290076275c3258c2709c63dcc5cd905520da40146118f890d9e004c7e38955016a151409180f4802712ac08282030ba601dc047833d116a0bcc38c80130455008617580d1183607dc01d89d70b82094c14480970aa20da4342875b0eae00046138b9b0efa2cfc0298125097203543ff87170f9a00cc0e28abd12a2050c2a2852916560c5200ecc1f107200ec5e08c2913ae192c6138b9b009e242c60c80d1003a074c2e5825b04ba0374611401d800e00ec60f8c27009e3ae44eb8b9b05fa2aec60c80d109b22f0441c890b1bc602ec7b98ee71cd206641d786f1116e1b4c005838101de056c82a830f1852192c8369005183601ec0fb84ab020a080c2e980c10eb61a8c00e8b3f0efa034460f88390eb6337c3518171092e1eec1e780c3184500760108697060e14a40d8840318463e2454e86af0e92182c00e40c193ae307c5cd82fd018212ac11f8dcd18362cfc3be851f1caa378c41c8bc1061e136475c906d200a035439c860b07623a8c13a80e3067a0bcc2ef81fb03720a541cd90870db61d3c7c482b081ab035c60d40c198362aec60f883917820c3c09c813d0ff61a941b280f6816737347348c191bc6056c00c804d093218fa010c37f0041028e60f8499029e076a04cc3391cd21dac080407b9836147c60c8de302b603ea03acc1901a2127c03a824f018101d63c1834301f1014e59f87ab0c5a306425c85508077308c01d8c290b0a3062018cc19118200c201dc03b184501366f183af1cd220ec080403b816630a460f883901320b347b98007069630640ad80d10a36127c01d800d184e2e6c19080a3009a090c4f080d4809b307c614834b001a15e40818fc71072127c041890d0cd2395c8368e6909b23ae400583b1200a3734432833902ca22d437885f720aa378c03a888f01de013445f85db047a1264460889d023a1c6c42981a1070900ee60c849f0132146c614834b016641b460f8839000e39a426c8eb900160ec47b990051dce0e046f183af03321bc445b80ef184e4154041805300763f1c024804d10ae3a8c3504053983e20e4614834b1832127c613808320aa3dcc0038e6909b23ae40058ee70702378c0cc83af0de222dc07780990a3603440ad80b320da0b341d890051b9a219441d8053093e30a41a589cb1102192c2d0871b1032214c38884010bfa0ff403d81130242077a029c8b502023f1c029411d8b4210ac45d8402820720e4440845d0b42194a051c4b70f8220bc0af81528093127c0688c29183e20e445a85f502aa015c44e83a7029a051c3e080af0092) (ReplayFast.packedGroup 6 0x102c2b88c270df601b40de842f0cd62e6c00180af113a069c5b6847c80270044614859307ba0014610800b183e074460d890d106614fc2408c230b1e0d240428c210cde00c2008cc27000a00440058c210f6e1ed41f48c1f10662f0411986df0d2e0d9c2988861080500464eb800b183e0014610883301fe24341f586df0466309a005cc190022309c2cb8013184a27044aa83bd1452002c61484b11846146c21b85350415004e6118c29015a165c144849f0b1e015429a834b032e00bc18b400b801600146108c1b0f52238c4208548801700446138c29184614d42588c290b2a08742c0849f015a002c147834b0ad60c1402b86e5062e30944e08ba90321002e0028c2100ba033c13640059846001411d8c25002e17241bc8c29184e004c005877b096e0d6c39840179846001411d8c2506f217244e58c290a6a309c00984b7001621bc00b8c1b05aa032a00bcc271846001411d88fb1849002e6138c23000a08ec06f81d30015004e6138c23000a08ec2e483790a6a037c2ce84bf0017002c60d847500c1002e1bc81e6800b0014009804b059a30a400388410a4e074c00b8c23004e01cc1b58c2706422e6c0298579071206dc0058c2506a6116c3bf81c90039005e60f801303a630a40038841000a306461186670a6a0dac0c44013800e306c60c88e30f5230a44208005002e17042588c2306d614d41f780bf184e03141518b9b098e004c2b1800b026200cc3708abb0129004e0028c19102e004c614853506d612c40688c1f00de165404f80bc802f001c60d8c1911c61ea46148841000a00645ce89cb0f8a192c2d08c2306d614d4613875506421df437d800b098e307c40b86cf0026005c03380448033001c60d8c1901a2238c3d48c2910820014612847f00360dfc6118535184e0a04190800b183e1b3c3338585094a138c32587550df6148c32384c702ba205c02880130032045200dc005184a11fc0038c1b1832238c3d48c291082308c1b58535184e0a04190877d0016307c367866709c61614252864b110a1d5455e86fb0a46191c1ce84c70a9e144c40b87010026043400cc49d002d002e471884110e6158a003c00b1846001c2e0800506d630a41f780211831005e61486dd0412065c2d44007800a308c60c801902b600e441c84d91852309c82a906d0792001c734801b1caa088460d851f0c6e0a640058ee7008240140738585093e0d2c75c8393010622dc6f18049002e215c15f823f00f637340fc808b1d46080201ccc1f184630a400580390b0a306201ccc1f000a308c6148c27173614d41b589d71832034400c82eb0d9e00e425b84b30f8205e436880a7075a206c0aa80bc8073001460f8c19184600640058c290a6a0dbc046856b037d00a6056802880430dbc02c401d809e2e6c002836b08fe20e4243801d027e30a42d080930696046403480390659006e0028c2306d6006c00a81d30a4e002c60c8019184e2e6c1c48021183e21c412a82510a76192427187d900e900860278487003a30a42d080a90715007638280b080370014611836b0e6630a2006cabd0645002e61289cb173a001460c80d118460dac01d8c25003600146118c1901a2272c5ce8c2700160bac614801d001a1eac3d380208077306c29381d300bd00863be8c25173a1f5c30f401d803a06da006cc2513961f5c01088fb157603da005cc250036307c076801b183e2f0441c830f184a272c5ce890b184e0014611836b183203440058c290a6a0fbc35383a90eb61bec291800d185212c429a877d06d630640688c25000e127c345858f06920d2c05b8581034a127403381ad0de602740318553024a087411886850f0e00f404d401b800a308c1b58c1901a230944e58b9d00ee00ec6118c19093e03446128ee7184e006c37e80470b7a16d4614859f093a03d425b88fa808f3b9c0038e691bc606641d78c19184600ec613801b1d461b6445b849f02921b3c45a80d10dfa147c7ed80050792056c7e28c25008240140328e5510fe07c415f80471d76016c3ca810b04aa1cda02dcdcd049607e4836811720aa058c045806b00b6080203bcc1b0a4e074c02fc38900a6307c175806510920f12029c9cb173a20e40db8c28808f3a8c28f8c2508e241b46e69055049607e40458f89113d006e60f8839184a272c5ce804712162ec45dd85a10c0a001402080071cd2378c0cc8393116e136475c8c29036e005c42b82bf1caa21fc82a834b20da1df428f8c19093e00641e4815b200a3a8c23885910b9e3734055820103f21c1c00d90830e920124563831311620f8a023c0050082001c7348de303320e4c45b8c1f09b23ae46128b9d139620e461481b7002e215c15f8e5510fe4154836851f1fb6306400c83c902b63f148028ea308e2173c6e680ab040207e4383812f112e006c2e98fe3009209c402f403b984630640028c290067170400c836b0a6a1a9c1d4822680431df46128b3f14fe255406a81e48017074c0e7800a803b09541e2401980ba143a009c155008e0f1c03e400d984a2704050400b8b822352002c005184a002c4e58c27001a1f5c4aa8c1b03a6004c4bd8405004618ec33685c10aaa081a009c013184e00140068c1b03a6309453f89cb12aa1f5c0058b9d0af21b0c202845d073a0b4c55d85c102f6047c6114013983e00140068c1b184e1f5c61289cb0016)) (q (ReplayFast.packedGroup 5 0x1c4010801f043a1e1a010c019002a30744208011003630a40e180ad114e2e242d0801d184a01c45c280210dc218ec6134021983a00544208019171216845c284b7015a12540108015183a2104008853105b600646148341184a2e242d08b85096e003c056849501a6117c0128019141606446134025881210c43a680f30d6e081401f819d04c9008661483410f0203cc07a8c22803f210418e863b184d007624a801f01d5006e4538841015a125400780d30fb2272c4ef89d713c229841a38c250cc2202c07484730506235c10e801b001e02b4069814b02ae00a424a818d0b6616ec264802d10a602043e184410236107400e850b03e60e8c611401d80fe022200dc0250432308a00ccc271736307200bc9df13c22984612866102d6169a00ac00f00023072009c3791845004660e8005001d002e0d781a30a89002642680031396043a003c90d109a000c60e800f0002001407f8007084e2e2c4ef89e106a619842af886d0a91001e07f8003184e18ec4f0810e8007001c6108c2700063072003c00f000a3072001c0030012003c6768005064219242bc80ff13c20702001c00f0006001460e40039dca3084001800f0b422f0461184b701ca05a438d81a116d630a41a58f89001241b45dd8bb119da001c1bf837906d61f1c8028f731b9a24340058c2119da03fc36f863b184d002e131873f14da06c433180af04f230947e38a8506c6076c083800b1bc5001e6768c2101fe001c36f863b184d001e5e085a1184612dc0728c290a6a0d2c6108b6b19da000c4868571005e070c38d81a10a62309c008800710a6171c052854106c6218460e40078fae3072001c4b71846168407a8013000639a45e085a302762dac25b8c2918460d2c7c480091fb6003c8368bbb1762168427780f1184e41548418abd157614d438d8c191bc6056c12b849f04260ebc0cc8f7302220de41078279200a00dc75c86f11b9a17dc41d804d0bf6001c1ce8387099e06c46128fc7150a24240ed85d30c1607b414a81d903f6177c17981c7022e20fc150870d1d4a0c62003cc21000e3072009c4b71852308c1a585a106fe14d407a80f104263062001c00f00063072008cc2115761e72005c3b11fb6091c021828b046a0e042fd89091cae04b445b883f048a1bb460e8137000639a2004c00f00023072001c00500123082000cc27002a308c0018c25175225543eb8a7f00220014610800b183e074460d8833083215e44e5855501fe1a04614840503820ef431d80010302004c1fa8c188027075c2054003800a3084005801107ba004c3dc8c230692163c0428c29069614d460f868b0b2612c44868833002a) (q (ReplayFast.packedGroup 4 0x2460e400b983a309c0098c25001e2af4006839d00161f5c001845c8027210460e40018002043a008c0010045003e0008328801b04d4000c0011839002e6128b9d000a30844208c1b11c61ea461388fd006a25544e58b3f0efa18ec33d84fb10f6002c0be80cc80131efc002c005001d0006000800e8007000c0088c208007306400b8015002600640018c2700122e644aa8c1f183a210444082d3001a30a41ce801b1412284c06487ce8037218c61140038032004c60e88411102000c60f80170f6612dc23284fd07e2036c6114019801e000460e4013801e004c6128473003216fc1f2865a8033005c00c884d0006043c6134019983e006460e8841002e00546138a1d021d00666128c290b0a308a00bc0171082307200bc00f1832034c00a817314c21f6405780131396277c612866108e6196c2e4816b043a24343f28c1f0036307200acc19002a004c00780d3092a006400b8019092a003c0698015183a004442088a7003a007c01086df13c2072c3218760804300845c289df066d007600a8011183a210400c801b170a2e2425b85a1003a03946114017983e243442680031712272c00b40219082003c0698495003e0c7431d8c26803f0874015401d802a004460e88a71082006400d8b890b4230a45c2800f015a1254069801d184a) (ReplayFast.packedGroup 1 0x11842001460e4001983230a40038c23184e307c33380010dc21b7c0088c1c8003307c61380131846199c000800b0b0a285429480031836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408044008006000000080004000000000000810008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408044008006000000080004000000000000810008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408044008006000000080004000000000000810008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 107, 158, 175, 205, 206, 219, 230, 234, 243, 250] 0x408044008006000000080004000000000000810008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
