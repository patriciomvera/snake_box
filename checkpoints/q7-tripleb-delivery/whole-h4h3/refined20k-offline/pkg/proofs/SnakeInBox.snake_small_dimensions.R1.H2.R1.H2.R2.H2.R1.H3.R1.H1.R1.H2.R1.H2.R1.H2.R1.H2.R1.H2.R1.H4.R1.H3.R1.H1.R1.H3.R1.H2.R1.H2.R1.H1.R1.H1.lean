import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1121ef)) (.fork (leaf 0xda1a432825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1288a0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec5a8b3)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x12620c09803)) (.fork (leaf 0xde1ac3384f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xffdf83ee)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xca58d240)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134e624c2)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433829) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12c828)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba56d236)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x126645274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbe15c0f817)) (.fork (leaf 0x105175) (leaf 0x1508f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x105e04262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd259d338)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11161b434)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb836e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc8250)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c6b8d3)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xce595242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d61b435863) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbf57723a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12a64d276)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xea1942a845)) (.fork (leaf 0x1021f43d875) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x134838)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdcdb2362)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6565234)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x122e3e272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b414)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd5da4346)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d673282)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f82e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc6d8623e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3345688d)) (.fork (leaf 0x1922a444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x114621440)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe2dbe24e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x14968b288)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1b432825) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xe6dc6250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c668cb)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1322240c809)) (.fork (leaf 0xde19c2782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611421803) (leaf 0x101dfc260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10ea1b)) (.fork (leaf 0x1d21a432849) (leaf 0x14a864))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf4de2258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbd5732e4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128649276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10d613424)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14267d284)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4561234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1398c2)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xfe1dc33857) (leaf 0x151872))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x107607262)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd45a1246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xfbdf03de)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023f44087d)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11361f26a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe0dba372)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x147e88288)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe95cb252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738e3)) (leaf 0x31c3385709e11e2284300e)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x138840)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e003fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x122894)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1408d0)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc157b2f4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xa213c2684b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110619430)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdedb624c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 23 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798e7)) (.fork (leaf 0xd219c32849) (leaf 0x149862))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb8569236)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x124e42274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43b859) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10a60d418)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd7da8248)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ee76282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x640a813024043084)) (.fork (leaf 0xda1942682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc8589310)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x133e604be)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394568a5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x115623444)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe3dc037e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14585a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4778ed)) (.fork (leaf 0xd219422825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xe65c5250)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da394668c5)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0xde1ac2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x130830)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcb58f240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13666527e)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x112a23)) (.fork (leaf 0x1d21a433849) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3de0258)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbc5712e0)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13b846)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ce12422)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce19c31827) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12a8a4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb355f2bc)) (leaf 0x11318f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11fe38270)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x106605262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x123816)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023c440871)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13583a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe05b9370)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144858)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x1021c437869) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcf597242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1386694d0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xde1ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf7de825a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc05792f0)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xde19c27847)) (.fork (leaf 0x1021f43a86d) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10fe18268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12681c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xce19431823) (leaf 0x144e82286)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21a433865) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b806)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x124818)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13de744e6)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43284d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc758730c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13365f4bc)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x15623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe35bf24e)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xda19431845) (leaf 0x149e8c288)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca1d432825) (leaf 0x14685c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xe75c7250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c6a8d3)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19222424809)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcd593242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1376674cc)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1b435863) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf5de4258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12964b276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10de14426)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee5d5254)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5563234)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121e3c272)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf616c1d81b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae12423843) (leaf 0x108e0a264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd55a3246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x141852)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x72064)) (.fork (leaf 0xda1ac3282d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfcdf225c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11f88e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12789e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x148689510)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce1a433863) (leaf 0x14785e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea5cd252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11de34270)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1318b2)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd159b244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a66d280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x1d61ec35863) (leaf 0x14b866))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12e82c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x11e88c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d653278)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb215c2a853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110e1a432)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b736c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d21a433865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf1ddc256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb956b236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x125643484)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434839) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10ae0e41a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd8daa248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1428d4)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b42682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xff5f73ec)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120890)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1346614c0)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec568ab)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe45c1380)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14be9028a)) (leaf 0x3dc3f8780ef1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x114a27)) (.fork (leaf 0xea1a432825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc5a8b3)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14620c11803)) (.fork (leaf 0xde1ac3382f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xcad8e240)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13f8ce)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21a433849) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12c8a8)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbbd702de)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x126e46274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ce12266)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12589a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12a824)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb2d5e2ba)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x105e04406)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd2d9e33a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1ac32863)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x111e1c436)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x146685508)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe7dc838e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x108a0f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xced96242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13866927e)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbfd782ee)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13c848)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xbe15c27847)) (.fork (leaf 0x1021f43d86d) (leaf 0x185703604))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1348b8)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdd5b324a)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144681286)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12b826)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb6d66234)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd65a5348)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13de74282)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2102202402803004)) (.fork (leaf 0x1da1b43584d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12f8ae)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc758723e)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13365f27c)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2d44e895)) (.fork (leaf 0x11e23445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe2dbe37a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14968b514)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4768e9)) (.fork (leaf 0xda19422825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3ac668cb)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13783e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15222414809)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13766727e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110a1f)) (.fork (leaf 0x1d21a432829) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf55e3258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbdd742e6)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128e4a276)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10de14266)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdc5b124a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14267d4f8)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x148860))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xeddd4254)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb4d62234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x132834)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd4da2246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13be704de)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x6704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfc5f13e0)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11f80e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x113e2026a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12781e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x148689288)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe9dcc252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1388c0)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x131832)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd0d9a244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x139e6c280)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11e80c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12ce52278)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdf5b724c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xd219c32829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf15db256)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb8d6a236)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x125643274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xee19c1b827)) (.fork (leaf 0x1021e43a869) (leaf 0x153876))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ae0e264)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd85a9248)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13f677282)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da1b43284d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x120810)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13466127c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3945a8a5)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13683c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe45c124e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x14b68f28a)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca1a432825) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x108133) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8c5)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11862926c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1308b0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x136e6627e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf45e1258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xbcd722e2)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13b8c6)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d613266)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdbdb024a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xecdd2254)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11a804)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x106e06262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x5a034)) (.fork (leaf 0xe21b43584d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xfbdf025c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023e440879)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1358ba)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe0dba24c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x1448d8)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1298a2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11c63126e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021c434831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x122814)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x140850)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x5)) (.fork (leaf 0x1d61bc35863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf85e925a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12be50278)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xee19c2b847)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12689c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ea3945a875)) (.fork (leaf 0xf21a433865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7d68236)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a8c4)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0dc17827)) (.fork (leaf 0x106a0b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d264)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x124898)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13e675282)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc7d8830e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11562326a)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe35bf37c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1468dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xe75c738c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x102dfe260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcdd94242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11d88a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x129e4c276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda19426845)) (.fork (leaf 0x10617b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10e615428)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdcdb224a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x142e7e4fa)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb5d64234)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1422741081d)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10960b264)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd5da4246)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1418d2)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x73066)) (.fork (leaf 0xfa1b43582d) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfcdf23e2)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc658523e)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e8cc)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15226444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x10714b) (leaf 0x11462126a)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe25bd24e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1478de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e635270)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x150870))) (.fork (.fork (leaf 0xca15422843) (leaf 0x105603262)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd1d9c244)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12e8ac)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12de54278)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238440861)) (.fork (leaf 0x20220438841) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11161b268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21a433849) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf25dd256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb9d6c236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xae15429813) (leaf 0x125e44274)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1338b6)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd95ab248)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11620c05803)) (.fork (leaf 0xe21bc2782f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xffdf825e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc9d8c240)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134e6227c)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128820)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14be9051e)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 44 4 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c432428785020a1c1664585907620fc43e4417882a234420b422795a2089c569456790be19842a6425384a621a2127c24f10d1158e21688d7085d0a3614682c88ab71b7c164455190d60c8446a831c86430c84435425984b221a22a7c8630cc217942a3454d90be1c542af454790c614243f386008a870b5c16882c68a7f0be431085c10b7514de0b984268a6b20b440a453382ce087a298c2f90b8217842dd452f87060dfc165452d8702129c1b9452b83ba2192294c8270fea213228ec871104620e428e45278cce19b443e451f905a20bc1ac451d903221c228dc74d0e9e0b2228bc8710c42240c164874d103514462b1885e8a1f1c3c383887c89fb159c42f41258246049416544f7843e22ec10d44f58142085425784b510de1d4440944f3868a0d0c16344f1810603fa277c327065a0b2a276cce519e911162228b3289d7111459844e9888a2cba273c445165913962228b2a86630cc452644e38662292a270c3311491137e1988a4689b70cc452243e387c628fa26cc3e3147913561f18a3a89a70f8c51c44d187c628da1f2c3e51441133e1f28a1e899b0f9450e44cb87ca286a25fc3e5143112f60058a1087ff0ffc4df44bb87fe26f225cc3ff137512de1ff89b887c30f844cf43e787ce263a250c3e713190fc61f8898087870fc44bf438d92e20e341e18962893f0e344af449790ba147a24ac85d0a39122e42e851a88fb2164287408990ae0222239c861014211be1e4811488d30d24163446785760c6205bc0b7058d116617b853f0da214e2226c11910c1111e5a28b47057b0af44354445964e0004594444394461734512444183b2219221fc86500aa21aa20ec7530eaa0b220e0c1c10c11106e17f8061060d1036431860711da1812203c99713320fde2a3886687cb285417c8a1687c728cc51a817582ea21921eeca23116a28921cdca4f14a20e2e0d38864866329041988a42871328044ff89d5115e275a005c9c300160fec1ff89fb071226bc4df89cf00160ffc1f089fb071227f44f189e513aa275c4e589bd080e26b21c4c9ed13d6269445189a68017103420d83ff13820fec4d983f713460f9c4ca83e507160e6c1ee83e30712002c6798cf11249002e005893287130e244a043e387c6252a1eec3dd12b10e6e1cd896887170e2c4bc43e587ca261a20dc9c313a510361ff83fb07c2279c4f489d513ae270c4e789bf1362101e4cf8997113a26621c6c38d129a0bc44a7438d871a25421ffc9b505f626da1fdc3e107ee26821f0c3fb07fe0f841e1838d12e625d44b6896112c625744a881bd129d0ffe1f8898287f70f9c4c843f787ee0fc41f2898487ef0f9c4c943f192f6000c4be43e793120bdc4c543e587160f844bb438b87360e2c4b3439b87ba0e6c4ab43dd87c60f744a443e387c60f946788cef12450f96005893087c70e2449f43e187160f0c4b2438b87360e2c4aa439b87ba0e6c4a343dd87ba0f846778ced12410f86005892e87bb0e2449e43c387160e344a9438b87360e2c4a2439b87360f0c6768ceb123d0f0e005892c87370e2449d438d8716250c1c6839b19d2339c48d439b801624a21c6c389126d0e2e1c5838d19d633a448e438d801624aa1c5c9390713216c49a400b90ae249a004c00911d6002a1c3c00911d2002a1bdc00911ce002a1b5c00911ca002a1a5c00911be002a003c0091196002a002c005111a001a198c0051116001a17dc0051112001a001c005110e001a000c001110a000a17cc0011106000a17bc0011102000a178c00110fe000a166c85d10b221e2165c85b10ae21da164c85910ba21d2163c85710b621ca162c85300150b0e428800a8583211c00542bf9016002a149c80500150a46395800a851f1a84003428d8d16000a145c68300150a26340800a850f176c00342858b6e000a140c551000d09fe29a800284fb14cc00142698a62000a110c52d000d081e2958006840b14a400341d58a4e001a0e9c4f7000506fe27a8002837b13cc00141bb800613ac00041b78006139400041b58006138c00041b38006138400041b18012137c00541ab89b600220c4c4bd0011061e25d8008830b12e40044183892e00220c0c495001105fe166800482fb0b2c002417b859200120bcc2c3000905de160800482c70a4c0004161852200020afc28f00010576146800082ab0a2c000414d851200020a5c287000105261408008828f06240024145830e00120a1c185000905060c18004827f0604002410d82fe0012072c17d000903860bd800481b705e400240d982ee001206bc14d000102de0a58000816b052400040b3828e0002058c145000102be0a08000815b04fc00040ab816e0012054c0b50009029e0598004814b02c40024093815e0012045c0ad000901f6055800480f702a40024079814e001203bc0a5000901d603d800080e701e4000407180ee0002037c075000101ae039800080d301bc000406780d60012032c0690009018e033800480c30194002405f80c6001202ec0610009016e02f800480b30174002402b80b60012014c0590009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbc435b479585ee027c03f429580020a741e982948f270bdc041833f00fd1e4617c819f02de053a004c00910a91e3e17b85388a6f210443788430a6d171600485c48f1b1f6c3fb87ce8cfb09c433e478b86f222841b941198232047220bc41710d9109e213886e8c6b18d443346338c66219a31cc63910cd182630488628d1b0004346436b86d620323c4c79110dd1e1e3c3886e8f0b1e3c43744d7870e135a081c10310bd1e0e2af885e8eff158442f46518ca221a2326c64d10d11cbe000829486970d2c3974411882221b23bdc2f9029d1de617b807e81fb03f442f4107820e217a07fc0ff10bd0406080885e820b041442f477785e200b20efc1df10c90b3e00282ce8b771064436440f881e21b220ac41510d9104e209886c885310a4437442f885e21ba216c42d10dd076e0ed8864839b073443141c7838e218a036c00300d9070e0e188628393072443141cb8396218a141c2f90b75001e003828286370c6c43545ff8bfe218a303c60710c5180630088628eeb0e1c4264323864621aa18cc31910d51dce40c88708ee3204c438476d8c62219a3b5c81b10e11da640b88708ecf20544384117822e218208ac11510c1095612a886884af095c43444dd85ee14e2266c64b10d112e600484dc87e3133425c8a09141628044ff83890ece12e4504838913fe2804505859513da27c44ed89c307e11d9e42f812b13d627c44ed89c307e112e625c87670ed212e44e183f113ba271425b86c5080e12841e186f7093e256c449895c8ed312e44eb89db13860fc23b3c9d513b6270c1f8476586ea14bc1c0837d03ee07ec43d41c5838a218a3b1c2e505d60b1a3b0c86f095e21bc0b983fa8ebf171c431475d90ca06840b684408eb71bf448487028eb321940b381e703c51d464308277009e04523a6c3db058d1d2e00484c509b9046e08d88608e871f4448587c88def1bdc4b745a78b4e32e23a0c5a7196d12e625c89f6880f101c4cd46c58d8a26a239fc7f70fa11cf6050827704291cee64a87fb192d1ce65cb832f17310f3e13883cf0b06045a39bc00505951cd6586827116151cce5708abf158d1cc61838891060502be05780ad08811cb615383588e5712bc392c09904291c7610e8215085e01ec348471b86760ea41b041e183c2219237cc16f10c91b46413882310f91b36436882f054e104233dc0a10c5712bc10a4603890a064423245138bc217a4164427b9092144a138c2710c0609ec43246038cf62182138c27110d113e6434825f0c550c7e18f886a897b17ac2f682c8885710ac43743fb8912180a1f2c2f109f10f8e06b8161058d0f8636886cd0591047e430844d1142047a1eec38106fa21ea19ccb9706722e62198c701121a1bf2005c3dd0df20cc41f183e714620f9400589c307c2272c25e838913bd002e25e838907f6278c4fc800b14251be61cd8a5a87bb29bc53686f914ba0f7452f46f987ce28b426c84e3099f0e6c52c43e7899e1be425c89f907ce0fec4f246f9941e12e44fa89eb13da283450088b113fd12e61f389e113860fc61c689c687cf0e341f089cc871b12e437c871b07ce0fc437b838c8e37101c4ce46f98d8a26aa37bc86b10ca25b402b896a8ddf2c640038b1a8ddb2d4c0028b548dd72d8435a8b628dd330741e58c1e8bdf21b4645847b1919169e2d3886c897733541c38cd687ff33740048cde87f70f844e883ff0d8a0fec4d743e1897617bc20383e08bdf1b144d64407932e2664203808710bd0e6e527839b10d217bc52846db82d2079c0f046c5934a028c4d341dd867a0a6c1b041d990ca076406d81dc85f70bec16546c3856a0b9414a46bd8a0a182235cc00105b21ae235dc7e50f951ae614e82948c6f18dc43346b789fe13e2317c62f10cd1a9610e821501320b2c114822310f51a8e04c82ca8d432b44569864110cd1a7e4388813121e2062234c34708d11a7643888410e8a204a0bcc36f02f20dd234dc861087e11bc43546038576109a2f3c60310c50e2e1c585e710d11a662c782cc8d2b0c1c20d886d083210440be86948d2f049401d81008d2b050416545658aca217a349c17104291a4621c843b05951a2e06080c5058d1a2643583cb06451a1e277830084a3094412d88c90ca51a163f387e910da0a9c17f43d790da1a141eb87c88d0b1f243a5886e8c2f21bc1598439086310c445c842a8c271b8437e423195a208c4569460f8c26183c43e46118c22185c43e468390ca21ac2e784850b6e0c640ec81770d03036c165455b8dc2156a334c6a70591199636f86648ccf32ec25a8cbc8ccb1a9c37f46638dc21bfa32cc6a90ea61f2a32bc8b703bd193e3cf87a310f919163a4874705910c7618e886a8c872a2c550462d8b22164c2e4411d823a2182315c25110d1183643281e3117214aa302c86104e6047a2facc9f06d632822eec8c704a1176e5f2838517cd17666378c710f4e1ea4166411990c2227c08c45d797762f322eacc2b069630b22e5ccbf0b95174e32888688b9f21ac242831c86f70dec66445cb86f6331a1e5c3cb10d5172641e883910f9171e42f86610ac1171641e867910a9170e2f287d08b730d74468835e8b6f2194242852a8b6b31bc21e8c708b4f32cc24e8cb486f7330c1bd8cc48b371c54392858a8b33189c31282c88b171aac38045878dba161a2c4c55f10bd161e36d82c883c7) (ReplayFast.packedGroup 6 0x1dda147c28f0f0d10be213842f05660514165433386660b2a04dc09b00fd2276434826d1139237e6348805110e235e63b8c790b6a317463148d5950a07f4543416990de05a421d856291a329cc25044d788ee135a467c2a705f9135e24d84d68c672f14203cbd917dd0e36433863311ee18d21c4c38d0712101a465c085102523265d088bf96ee2e2a45dc085070616e20f7ca8503de2a1a45cc8630596204c01c885a885721bc21588d5085d22de6288c62916b21840508114896312c43b448b38fce1f2a259c1ff04020b1a21bc841096621ba21ac437086922c6568863d15a516f62de8282915f28044ff8137027a0b2a451c86104e60452450cbdd17e1227e59a82a9166d22760d2824e9127014c4174181830221ea448c7db0fca21f2446c5130f95222e6338c76911332542468c96910f1bdc374837b0e6a133c2e584e2886b10d443d488595662b1a441c53d09b90956434824f117e0952440c2cf059521fe283858f0ac921e623686028a97152c26e487790be151433587828e7b12bc0b9873c818f217c2c685410a21030e06180c7058d21d632d88550ca5086610c88b704351d4e3a9841d097a0f92439c7d90fa5216e43181c71166073242cc2a506fe0d82266c4cd11fa194242bc50107c9065e0cb82c6817f0f0405f83a690ab178c2ef82c890a7140c1f2485187aa0f4c16347578eae21c2427c301119e0c12426c85f0cba16342a087150a21212e32d85e50ca5212624e8768901703244054847896a1dc20fbc1f103ee14ba422c1ff029d210e1fb885e907f09c4136865090770874452821e8caf219432b852a906f12743b3474d87b21d3241ac81b102602142dc483185361cba417c031018e063c3bb482b82b2072a414c0351019209614f872e904309c413684cc903f19dc32a86509037079c0f5852e9033097c1338650902f05b43bd4815838622f40e2481383ce07ac165481181a20f041d3480d854e11e417f480b84da097c0c6825a886310c4437449d893a21b2404c863007a07ac0e441a9806606a43bb45298d661bf21c3c713070e19b4294410790be041c44d8100900f31346324803989a3182273cc3f1826139a3dbcbeb17f91e8e5e08bda8f3f2f045ea479d973a2eca3cdc447170d1e665b98b868ddf2dcc5c646eb8dde1baa3afcad715d51c9e56b8af08dbb2abc5614697955e2b2226dc4db15410e6e1cd8a7c89cb298c53e44d3873629da250ca6314ed111e22384a109a6139459e4447888e2dd2250c5f509421e8c58145f58bde1e7c57645ef8bde1e7456c45ef8bde1e6c56245ef8bde1e6455845ef89b61d7c55144db89a2136c54644d18736134453c439b897e0e6c53245b18032005c42f80bf0d2d00b6007800d05e201442a1802c8a730f2c393407f85ee0304041820100fd149636e853d05ee188c2a585388a47200c29244ed9096148a249c8490b610bbe24982ee871b0e343db4407871a27c420385f5140d12fe1c684bf09da27ca2d3c5ef0b4d1eae2f787aa8def1bdc3d5480598da31f2400cc6b18f91ffe6368c7a8ffb31ac63d47fb988e316a3facc4718b11fce60484ea8fe32f8c5fb47ef97c22fda3f6cbe117e91fae5dd8bce8fd32e4c5d447e1972a2ea23efcb9517551f762708b7e888b2bdc22247d795f211123e7cacf15c51efe5548aba8017002c54c47b980162a5a3dbc9f1097d0e363db838d13911ede4e289dc87ff33341ff44e399960ffa26ccccd19a1133e6658cd087cf0f9c540449f87ce29fa005c3e700162a0a1f8c49f14cd0f9e3db84cf09c613641f883e7145d1ede24f8a6a8f5b127c53443ff999e0ffa1bdccc106f5169e65885a68f5732bc2d34741995a1d0239accab0e8117be64485ee8def321c2f746ed990a1bda374cc830ded1b1664086c489d7306c27544e9983213a22eacc170baa1ba461245d58baa30ca270cb4309c1137e5a084de89ab2cfc26a46eb9676134a223c4e50dd61bb459c844716911bb63768b568dd71bac5b2444596121112265cb07099512de58284b68ddf2c0425044e58f4613943778aff0e6a2c3a377c6ef16391e8e574879f95aa1e76560879b955a1e6654f875f9512136e53a84d18736298225fca05080d0e6e2fa839b09b613445138a03097d0e6e1cd8a528beb27bc276c9c513b10f0e4ae83c28977256c1e143ff89da0ffc25d8cda87ff0ffc67144ed89da17d425d8cd88beb0ffc67045ef8bea32742f78c928beb17d465346f78dee326c2f78c908def17d465246c58d8a32642f78c8e8d8b17d465144eb89d61ba461444eb8baa30da274c4e90dd2309a274c5d51869139e27386e91845139e2ea8c3089c31384273844716a1139e3768b5e89c31bac5b644df89be13842238b4e89c31bb45ae44df8dd62daa26ac4d509be111c5a644df8dda2d6a26ac6eb16d1134e26984d5088e2d2a26ac6ed16b1134e3758b66888b11142698735162d134e3778b24899713ac26587351629132e3778b22896f13a425b8735162512de3778b208943139c2508735162112863778b1e893f127c27083f11456135224fc39b14ad101e20384df09a6132c5144407873629521e1c4b70d8a101c25083c3093e1bda285c50b0082217a01bc033006a00dc3af414f85f206840b6814e883321b441782a708311b0e00086c28f2f0be41ea8153029d192e32588688d6f))) (q (ReplayFast.packedGroup 6 0x139208dc861012a046a23ac6ab08ea26fa455c6b30d620b2223bc8410ed50476430811d1156045a23ac47708ea21ea4f1c82d0ed1278630e876693bf17043b649dd980a13a24edc0530eed276606a82c693a7142428582fe93a30324084421f84da05b410f483390661dd227dc4fb07c9273e0698778939b032c06682c6912f218408d88970239272e39d87f493930ebc43d405780ae21924e3cbef138b254c60085d493832a143088a86825f04bc2ca886091db217c28888ed0ac926d64da83ce937f1ad4183892d10d526f61db8711054e0d5a4ddc01d003628044ff88af025e217c49b88608f6f16d42ec886e866f2e5c19b8b98866b2e645cb833510d50cde19b886a89cf1edc27349b98d6212f2334c6ad0cd126de6318c4b18a126d602a8864933721940d2899a8fe717ac3a487c88877218c0e68895039505ae437843b02d610aa21ac43513860e244f689eb126e02f44ea84be886b217c4eb89c30fe504ee0ca8199058d0416082885e826b10d409a813b0d2126ce0bd82ca93632b1c56d46db90be275c3f942318db62192113c231044e21ea4d7c1af001a0b8401989a684af095c454824e935b080c3b848d38dae1c843ad431d90d60c7c469831c93570ad419e88249353217c33589a492571b3c49549a7858e1a2c3bb49a590be1c54284877e93471b3c38886fe8d2712bc349497d819625f231ecad10c7a2b4a466c86304be071a396c303119a0c022e6c3b70e221cb20adc15b0b9a218a4bec09d0ef102e605c80bb058d10f621e844910de0b2c3d3897c931f20b44c749a1876e1c0a4cfc95118a926760508992933712142204999919a0d72213c86f0906109a4cbc2a51135229e08a88a7022d055e433815302ae218c32d876c932b028c26e499386ea234c1b9489b86c2226c1ad497382fa25ca4c8c16d0429263e4c782a710d9263e1da8360930f06dc0d9898710d126361e4886a8b9f01542e7498b876e1bfa4c4c86b10ca0134242831d00ce16da421c65d0a8a1e0a043c0871085261e32d88550c99261630e882d1039260e30e8866930313bc183468785aa1a1a4bfc15702a6218c433865b0c3a20b43b6497d80060b324bdc86d054e1a524bcc7150dfd25de1da895e8a531bf429486b10b31053e056814e92eb09dc22049738d121d6a2b3c85f0a12159a4b7c84112dd25c6328827103c525be4a7886e92db054c436496b8142045a226c44d00f204520adc15b10d925a607f808b0201259e19d80c9077e24124b2c3c901420dba34cc58d0d31258e28f8961854e21b24afc2a708d60bfa4aec1c5021a071a4adc7150e0104a61508306824f049c094887a92b30cf415c8830923f05fc16548df88d621b23c9c09f0f25015e02b886a910f00d40cc81c48fe70e2425f890913d512ee1ab88dd06b1110e43684bb11bd0fc62218a7310ca218c52f81ef07e229ec54747ad8976221a39dc91f0fe5139e39d891f09cd1b1625d86c48bab247c2ea46eb88861eb2223c89f0dd50f0e221889f0786111c5c644d5913e13522f7c443078617bc57844df913e137a3eec89f0fb9127e221849e92af110c1f8439b8786110c1cd43e788860f9a3cdc3c30886227c3cd44d38786110c26945f588860f0c2fa49558786110c2f78aea89b7110c1e184da89a3110c1e184d0897f110c1e184be8713110c1e183888f7f002c3df46f789761bda2d3c4bb0b4d1eae25d87aa8ddb12ec37646e989761ba23fdc73b0ff51fd639d87f489d3247c27444eb923e302c27549538e76310a4a8c73b18891c6638c8774929f05c43bd494d838a017c0e5494b833e068c163494990de05cc10e48ad90d2095c4568258928f06b40d782c6928b1874434826d124e22b412b463f8e662aac559463d8c7e18f416646d590c6097c0cd81c4820b041444781028da71b4c36a82c89287120c0b784409183076c46081e292830cec49fc52f0b7124f6196803b060924ee16c82df058d24e61d585b886c70d8c1b28214926f28042ca89fe8c672ef42ed8632926b12bc0b98216926721a40d2826d04ad24c643184ff0cd61802497c3c3088629cc26d492d86520cac43d492b8e1a1bfa494c86504da05cc0f049278c3a080c1368258924b21ac39c8ba492471cec48f8c4b10da2e0c4358b7917162e9c5dc8bc917ba2fc460284e9188a31544908c51188617546008bef17b22f145db87391741248625d8c6911ae20143d586e9123b0dec39a85cb123922363f3888c92370f2c18c47b98cb6219a005c4430f72248453888891236002a490c49f001522260f78a5c8e7730e43ab8c3a888721b45118a250e76110c433473b82b6218a25dc73b10de222443243c392420f0c28584ba9243218c25d80430785247e60783b71819247666983fe92370fc41f3448183361204232404790be031412f803101fd00be023802f0eed0fee1fd886e891b123424187cc9057079c4154915876e0eac37f490f91762164165490d87961c841bc478b85660dfc3c54909940204ac4ff428f851e1e12483c05310d524161d583a69203032437f43f787ee15141af487f90be163c283887f11e723cc3bf48fd8b22164c43e487f90fe217a47dc3f70a8a16e247cc02f008a1dda47bc48308c923d642f866b0a121622475c47b10d923a614f88e491cf21940298865091205cc0d1844091cb0adc3974787806a) (q (ReplayFast.packedGroup 6 0x2a7606480c1018a21b4428886b04862a4c11d897e953716e41ab834110ce21c430e8a7d10d62a663b08864952b218c01f8a8a910302644a7869102a22202549ca0d10e125fe15d893d10ca1224257817314461e5e3958690841f21c44bf8409018203144288243152a2a4c23d847910c611ac2f2879712a21d1410788648f2f11ac000847b0b321e5c1078864952b1a2c3c8886495270cf42dc497f81820314428802b048608dc124887106ae11e4431897f08f605bc432497f8d1600041ab847b08d61794432820f0e8a1e5c4a885988f2f1d14549869e841f1d84435416f82de1e443cb815b12fe219c43185450cb603f402085e50c0100ae4368865041e0cf4345816f10d6122415d8249047600ac06280c10486214439584af15292a5e2d487ca952b1a442194a938f02170a107c249047600ac43280c50182090c107886b05762a544388a93105a219a549c16f10e21b3c435848910da21445494a958d16150c14a886c841f083c06f80dd0b7221b2549c8670c3a1d9c25887450e392a361e5872106e10a5e16584ef052e0c12545c86302a62a0e23c81c486bf0d04367835e827f04fc41d420f818a0304107885110d9083e54184af0152090c11d824915160da41078865005605fc219848910d52a2e10a817310c905fe0bf8147059500ae01580630c190196054806513652a0e121823b1506219225cc3c709712a26121823b10ca2a0e0b9883a950311e417e49e390e21b3c4f14733959a1cca53fca7511dd173e2e7886a83ef21c43a2877283e707dc0f983dc94fb21c424e883712321da2477c51111de13f253cc8710ee61dd42e44a778326219253ac76d050e18d2537c153102d29b654d8203153918fe55f8acb0c7d29ae0ba883a94d3018c1654a67895a12e2025c0a1009604c40904a65807a0cb43964a53933e319a3afcaab14a5065e0ce81968a171d7c22340438a16010c431407f813e0cfc03f4a6381ca051c41d4a61854e0c1a147c175051d296e408886089cf1e7c2734a5986ee22941bc4a57854e103a52acad104562b4a529cab313611b6e43484c90c29167e50089ff0b42167c43e461f938621844f5893709a112fe4e184bf0db510f655a8ac70879080e101861f10d129460438510942f028450b4a4f8ce62e3a526c6a90d5e0b22525c6190c360b2225fc4bf071224dc4f64a498cde0efc50e4a478bd60a0a522c0a11471290e25b8adb15dd2906431803d038e018c02c8116947f0cf41634a3d82860b2a51dc0b5042928e61b788dd06e128c651887708f1714bc3c58375012e0b2a51bc153082128d61ac80a506c128ce0b88796896f281c25b4447940e111a265ca0709951f5e50387d6888b281c222479b940e1e6a518c9030ed528be165852f05420d7a516c7150e0928ae43682c702a621b44288691082d0ab619e82ad0e5d28a63a6846b08c9289e029886a81b7036c06c81ca849f21a4136824e819f033c027877691970d841ae82a11195289638a86fe80e701bc0398214944705cc2194a2180ae110250fc37900fa0dba50ec3a906760e9a50dc55b05f223a2478cb91124914d643886cf0a69228e4308055114522a643886d70ee1227632e86528c2b21a449988a9113918265428615150d10f656e8aab0db90ce66378c710f5210f2199cb9717320ce419946078c1223c4303415b82b6219a50cc26f0436038410a4141828216ea50bc26f0429109e4378173084d2856359898e94271aac38686fe9423188431182c8941f21ac244805506312836355892a889f124422787d094170d043b84a09893a1dca2d4c47b10d9168e2d185a90bb1281e57e826715f50f9e1f38a7314f528165d78341175910f6637843d18e1280e335876c8923124443549fd90ce1874416854502b619743b645978b2e167416649fb893a1dca0e6c0290399262e1d5898a89e3217c16380c309e127e604280fd01520d7a43dc8650322110230fc61f10cd07b60f681e910f523fe3e988ff0f910fee43783fb09120aec470842893ef0ea4153841a93eb00ac03181da8d1f2f2463b8bdd18ce2fc44ee899e8bbb21a4064825f04a721a42ee825287c31a3c1f0868c93e7000425949f18ab61bf24ecc04307c926260db898883f714143bf41f383e607ec297498f8dae1c8437e49898a261ada3e7c7cf157e2b2a4c2c34106761d6a4a9c70d0d9e1c124a8c6b30f95227e008801308d20ad41df836e8ff7032432647f593d6270c1c4471d8e3a21ba128c2510c991cee39d87fa89d713ac3fd44d589d61fd225bc4b709a9127e24f8a9287cf0f9c54a47fb92a21fea2eac95118ad13862ea8beb1805137e26f889f09c22e024a4c4df16f919ce26f8b7a8bab17544a944e9980e13a2337c0d313b1070628581c08923124443242678cde219c339826710bd19be431866f10cd10be217886e8d07262434148e98ec60b1c3a689aa86870b8c1a188e892871b3c4c2414f893a263a059c0b3029d10de4208437129120ae4158862834306844a149ef87a623a24f4c61d10e1207e40f886893cf187443341a985c206a21efc3d30572209216dc2db07be256236cc6d90a9510f6225843c93cb0f6419e829f0d85095e12b88689183230443243498402034c1a4879489af0ecc26b46b987a60d1c15c86b8899b133443449bf8c3217042ef82828113021c04444e58dd6) (ReplayFast.packedGroup 6 0x3c4d744df8fae137a222c44509bd1f763eb87dc89b311143ee437b86f61362267c37b099d1c9e39387ea94931c9c5e548818e4e2f2224fc49f11010f9e1f3888089972bd4265480b9522202a4c4ca7f10bd25161698a4880970f240254427884e21ba477c1b31311217610189448d5b1d5c41b42ed8d6a0bb22b1c8ef10bd0ab6356885685330a64156444f8b52113a0e0c15b03810d0e1e983428a33158c43740b3816a02ca0d0c1a110c90f7e19e83de892b015c24a448b80ae217428c419980ae122a0bfc0ab02fd00b60cc802c888f2cac22348af807e0eb45914597940227fc2cb88ae8f4b1e946384b3184ce097c32644fb840a13ea258c2df0961063e0c7818b058d247648e84468963063c25841a9835231ba55ec9cb17e22af204ac861025e0252597c21500f60872596cadb08111eb655f843c8d1f1ff45d287ad0bdf1c9c34744b78bde12da421c84310bd2a6e39087028cff148c33f42ab90d613bc16582ab06411a865688ad30d422a6a445c7fd11151a5e321869696572aac48e4b298d561c843824b2788f221b2592c23d048a0852203c40709d1072e0e5888f03911c66133885a87e30fc4405419590c6097c0ca8a948ce31f8c3388718964713bc1844ab185762ac2590ca01026227fa016c0cd005929be0c58a6e963f00fc23c83ad12760c22556cc4b15592c763b3882d10e12be647e88ee8bb32be443042fb98de31c42ec844b08920bea2cbc0050b2d229e4538860954f2a9c4304b1b807a2a02502cad115a608ae1158a0496330c3444a48a7814209dc453453985220b142ba8538962f00d41814b1595a22b4c31e822f04561cda589c9c50baa2c464908c5118952c3e5688ad3045e08ac2774b0d8baa319a585c0430f05125e02b8496961305f41654b0796de21ac5c187390f310886110878295ef297c431886514e607bc57b4b0590c6097c5414b038062217a580cb8b11c92bfe0f6885a9507218c01f8a82827304e409a46a390c611e43514af395e6132a4d9c06713652a3e547880a86170c2c17f4afd88f221b257dc327025123965d088e495f309dc239430b86160bf257bc4a10c852bc603d80ab13252bbe19382ce835306a46384aed8c862ad2575c6430db92ba619d87418a5e0de22e5c7410b952b8e5bc8b8a95c3298c48f4ad9938a2ddc5f78b8b17b22b5e5d088e517892b562e4881c959f21ac157832706412b3615a89cc910f24b40f683af11291a8e443886286f30de41ba82af0d452b2657784b6958b0b2c27782ce923f0de450f891e958700f419683029583028450c4abd93ba1ff44cf8c6718ee1ba423d4abb90e2284429a472f856a1cba558ca1f09dd232646488e4912b0c1c44a8304955f16a43e945f58bea111a556c7fd133e222e44587ac8353112422582ca8177013c05d81a88b7f16fc2e88a46955313b428a4aa78142229a3cec70d0d561c123cdc79b0e721e723ccc7990f392a96453886093c321c441689e095472b441178ad2954321a42f2861d0c992a7e0ad8600953b03ac17f44a98b76105424e84a8953718ec43e4a9390d217943264a8990ca1214435422184421442464cb8310d62dbc39c88c894db1c443c14a078dda11ea502c22f059503b607680eb038913ee25e84fb05911b0e47786c30a21270e28681c492ff054c36a47a58f421e9443e495982b6072a39ac7350b952556257866783ee21ba221c6670885248633389209247199c5028922925f29b44e1892e8f5b199c3d6479d940a1e721e1ca6d1386281c1e145ef938629b42f747eb940a1faa2ebca050bad0e6e4e1839a8f37270c536879a89a7270c26945f5938629b42fa491d938629b44aa44db938629b426d44d1938613421c4c9c30711190e53686428f7f29b43df400b94da002c5548abc86f7199c1bd45cb8cce172a472ca05176d22065368aa6901729b45524727940a2ee2016c0350059025604a81168d870edc17f469382a61dea258c035019d12a60ad876c894705943bd4181882a06040c3c411030e105223dc6670f562472219c4b31015109e257842680570ed4015440b94da270c26986431112136a107c0ab151905be25184a903d900ae0b7802b018203144368851048608ec124847b0816021443582bb041e218c0a9879110c9102e07180c1018a2144121808510ca1be43c884af02a221ac15d848909de102c219447b81820314345886d10a221ac2a189588817100417e44058b520bf2107c6ab0bca1f9c432848d095e05cc4948a2308820164348416f90da05bc43382490486031443680c110a200ac43880870c3a21b44a7840b02ae101420c416f853e1a2a015c86d054e00ac34580c904860314060823b10d60004436885110e205bc1a086cf0dc223943618359097a219c35a849d0c3a083c54c416f90da214423d886d10a221c42a1816e88f712ec43389e914fa2a62204c727096d083e3a281f70f021f220b7ca0d12fd00ae433887110d60aec12482370486032406080c5005621b410784b110a221c4204847b02de2192204c4bb08121e4443244b190a208ec30e8693141a1b3c416897f0962236454482fd0156219401d84890d22288a349c2bb10da12ec43284af129e12242018a22841f0304062886d10a22a6c12480c9018203144368851041e090c11d886b05762a4c54e88d90a860bf401d88810d25)))) (q (q (ReplayFast.packedGroup 6 0xf2408b4a6188d629825c0c2b7052922ce2f288b28d372184050869a96ff2f7c3f889cb0ffa1bdc1bd87350dd231dc633899f13ba176c5f84b7d87960f043804a1994320b2a58dc32d163521fe42f871510fd04a60bb81288e9f0ecc24d82a706c1177e2ef874e96f7059c0f08b75828620ea5b9c08706b12dc638f887c96cb1b3c15288cc8d03019c3404689864e0abc3448701076e04a2486c37f055e24324aec09312b907960b381e4969b21b42368a37946e21b2218c86f03ce07ac40982b308612d0e4328191090a2db2598c865090a01545ac49b5936a1942594c86b092210fc18c8b1791b20c6a48bc9170f9525fe431846d12fd2c4e020850312ed29a6133825f0f05289e4408bdd17e21fb44ee84eb178a21b45ec8bef16250296052807706e9269e16385431333252c4ed495f93320d6a4aec0ab13321ee24adc6eb10ca29cc53d8b42923b1aac4ad491b8036005404b852f06e9047648d811d0152022c1ad491b80ee01f41ad48d590be151438885108f7302ac049835a8f4b123c43546d584ce080c119864c8c37214c1644431923e10c22bdc4bf0dd629ec54787ac88f71ba423d451f8c3613721e2c861078a034445144f9957e24721fec7a518dd072e0e58862872721c42ad8766849f2a14543886511aa2d3208ac0a30af604520e4c3a912bd05e625a80a102f104661ad834106b60d5c4de83930dfd03ee1a0833b0dfd03b642d895d14d102e643886d70d39011622884610232117c4bb804510e20f6c1ec80ed10e2117422f811912ee1aac228846110ce218c02284570eae072405c853501f502e622e846110e2046443188670392011422f89770e2a1aac05c845d08be0cec59d886a8173198c37f89a30cca21ac1a0824f097a2cd405c886481db030c07380ed141a03bc1fe83f9097503ee07d891510b607144ae834107fa0fe444d83830a5e26cc02c831c849f118422888690daa21941fc824e8393080c30e84f8823321ac1ed83d9023221a4345845f023221a4432846113b601fc3a6411990e211741ec845f07b625dc35580450e2a046437086df0a2611844328871017207245b241198dfe2454061833b167503d638a86d7165102e61ed83d90d1601fc4ed874c808b21c41e8886f07b6117c1ec875710be25dc02283ab07761aac28f886501ea1ee43f385e510d61f543fb87f90172162c38f88670c3a0e1c28e811910951ee6432851f10e2217c02283ab08be25dc35583bb08c211443ab886310ce187429a87b904ce097c48a864d0cca246a08cc67710f902e642f886101720f2443080550231246e37084bc920f21c442088a88f73217c0e2895d16460ff41fc87b881eb219428f887110be01141d5845f12ee1aac23083d908ba114407a80df141a21ac4ed890701be21c41d589e70d56245437080f510ce21c41dd8665097a196c59c84b304a1241e0e2895d16460ff41fc87b8919b0d041bf889a8f7324541a0852f1135147e43283db07b2217c434868b08be118428f885f00fe21a228fc74d13b621aa127c863119a1b5440d83fd1135011642f804510ca117c23083db07b221a403f874d144e269a07fc203049d0116022887110be0d0437086df097a1b3c230845110ca147c42f845f10e221ac4328461039203fc04187b90e9a2a4c06289da81ff217c2f283db07b203fc345864d0cb6219a07fc45f10be21ac23089db01fe1d3403f8a928a3f218c433861d166207144ae8b1707f2243a0e4c61d10cd011642f804510ce21c422f886b08c20f6c1ec865b15421a2c03f874d13b62192022c87110be1184228875710c6147c438845f10be25dc230845708a21d5c433861d106e2784022886310be261443281c9120e021432b890710262dc448d41c98eae20dc15384ba808b219442c8863106a07240ac890f008a195a28fc74d0106147c4f088668a3f219c30e8767106e0cfc28f835d10ca0ff440d81c896e30abc4354b6d83d6013432b4b6b90ce2dac3ab8b5696d721c443387610d9e2caa5b4c599108d2d9e3fb862c8c5705cc3154141828210423a7c74f05052d96330864c968b09c45a24b638fee1f525b0c34705c52d6e1938b5a96bf175c3f64b5d82ce0b2a0f2c191102607925adc2af06452d6613b875c96af21c430e8534897312b425c4b2b90e218744168b36812b218404a8b2a96ab12bc15d8a2296a719843264b518cc2194a5a7c1a5099211925a6c1f505952af65bb88f1172222043ef8bdd0e4e1fc455e4b4b8d3a21ba5a4c22312590c9616584ef009a0c925a3c7210eb5277e30c89de968b05d42204b438ba22d064448a8e954f218402a8277154d2cfe04f899281ff099c33080fe91a3196c525864c8c0711c430145d189ca234440545bd8ba216f2553c86107922a9a59ec04d065a0c7259dc3bf074d2ce630e865b0c992cde3b489190ecd046e430812302352cd632e864c96672b6c2654b2b82620b2a591c017162f005400c88b896032e943934af58d961f4a171c2e30e5d2a4616b8b1687ff21ac5c1873916010dee1bd83fe94ff197432949f9957e12da4d7c4cb09bd13a65f784e88ea300943a845dd90d2066c2ee44e392922e3a267c4cf09c5232e0ad8a46912f0e2425047eb974a22023a4c0a1112d17be5d285ef0dd11a9e1da88ca87c327e442f41bb8d4e06ec1f045bf8e9218642df47d78022) (q (ReplayFast.packedGroup 6 0x21ac1e482bb141d2e8653b849116b526861d489a0973f18442f34b9d80f2086223bc84108ee240c3b847938f2623a25cdcbc516fd2e664e285db17dd2e5e2f188529727218c53b885b103621925c0c0e301d20d625b6c5a307f925ce30e865d107d05ee43582af064205ec52c48378a7a0b2240cc04309f91f1617088288d0f211c2ad8870808b0114433861d10e101162f28863007e2db419d87c5068220dc19f88190bca21944318a7708da27843e38045170221ac2428b93003a0a941578687146e16ec3b189729727219441b886308da27841658085054e12ea5c0c34113152db62f2886510c629dc23689e110321f143e385ed0bd62db42ad887096db20dc48a890e950f12741c94819950e1794432886710e218744318a77164621940f58b6d04e220625b6c5b710d52a1e432804d10d52786431815903ce072a4ccc8710da627822a4c8710b0e1a7229dc53b0a921372462c01b002a0d0429789928f1f0d841db83a90dfd0f061e08a1c893f127c54283e712ae297c52e88c5150d11f6021847c839b073443146c385a21e3a093c12710c9186e334861a812b165404a44b789b612da2bdc6c310bd136e26d857a802300444cc48cd8d9e2332238c1b308e105e642081788bbf18942ef4b5b96da21925aac48916a92d665ad886a96732ce44344b3d96b2219259acb3510d1180e16a860292272cf4435489390e21dcc48987668ce30b445c0411584e20452174c2e9112506ee4138670836f06dc0dd4b69875220a223bc47710e12d4e00c8015049d2c66434861d0cba193256ac2d310d52ac65bb8b150811299e370888294771c7c3dd45c58e461fe42e24a038b52245a439c7f710e5261e07c81c48e931d24430496f8b5220aa468c71f11a1247e11183dc91a3156c1c987050e121b4240ac76110d5203e2ad8b688093219402481e300c604823e0c4ad094e07b23dec52f14b11eee3688ad48ed32844441853d016f15bc2b1402782c2009c05b46f58e8a21ba02dc32300b60c62171c86503e604b20b2c16510cd05ae01e8b9882cb0b8c438885f02d6218c1d086f50df60e741cc86b505ee14f431186ab10d62e4c0b2885f0cba1e0c35a86ab00862034436416590d2035409d84b30cde21b423c82a702a62c6c36681650ed10b8e438816b10c60e8437d83990d6a1aac35986b1115621ac508841d05f21d9c4b1886d00d220a417182c68f1f0a6c58c88308ef72054431455188d6106a1b3ca6707b909a626e80a304da12d410a41ad81ae28ea0b5c87110da1acc3588b950f7a218435586b5035a1f0413483a110d61d144378b81083a0e741cc80c90cde217c4338525095e05aa134c98710cd06b637d86b30d620d9c3bd86b10d661e3c35a83a10d5621ac5ca886d05c612d41b386f504d21acc35887bd10c21eec1ce839916a6032406a88ed0b26164433784b305f222ac0d6852510cd06b60b5883d107222442a8838b035915462a8816d10c91e3e42f80c910d2179446888668ef7207450888668aa31dec0ad88671422280a0b5c86b10de05ac55881710576213c2a8842b0052247a0d6c1ad0fa10b8e14e82e286cf1bec13486b30d622e543de886110d60e841ce86b512de12d440783670d661ac406488690bca2344433436790be2d4c06a8b930cde12cc17c88ab0f1e1b64051836f13260d9c432496f8df6219c481877082cb12d43bd896f02ca1d025a9c8690bca16645a947bd81a221a42f288d110cd1eee35886b30f7a2e5c3dd8870972f2184068886911a2219a3ddc6b10d661eec50888668f772e5413487bb0f7a2e54435826907421bd437d86b5172e196c4334b978c9a1fec32988ed0ada137445582f9172619ba3ddc86901aa1eec43583a10df60e7435a8771096a2e4c33784b305f222ac3c786d901460dbc4c9836710c92e5635886b3173603540698b9510a221b25cacb950dea09a443886b10df62e7443780c901a2218442f88ed0b22164c06980d50eae21ac41e88411072224425a8b970e9a21b25cbc7d10a262e5c3118866973b1ac435987570ee228444334b9b90d21794468886697330cb44274b9781aa144c3c78865014609b444f866f096628ea5cac0c910be1bd413488ed01a221842c8859301a6035443887570df61ebc436885110de1fe43fb8b950c5a19d43688866972b1ac435987711422219a5c9c2b5106109a613488690d661ac42f288d110cd28f60ae832086d313bc190427d83c2016451e4269972619bc17c80c910be1bec455826904fa220c433436786ce0da44c8c26d13210c86435832111320c8a5c9c3a107322e4c064885f0a8a219a5c9cb950002021c37d8757029a0d643598837172621c25cac86b05360b8a5c9ca1110cd2cde59b88708ceb19d43ba4b8d98e632a450345dd90d213242ee4b5d8e9a21e2526c4bd059229344294857812601dc10b46af815601f410b413990c619844e98600826b01342954133826a04e40998690881b0eac0418358839b204c16581cd0a5507f6165881303fa1032238c6af097a215a135c4710e5904b643281a5090a09b4093400784d604b400341278cae07840268b5c80b3078402c8440824b04941148126922f245c3e64b89917a076a15cc38306b90a5615c8294962f21ac2448055162e283a5c3c3cb077e1d6a5c2ca3513660d824c3c8690c3a261c468411790c2) (ReplayFast.packedGroup 6 0x224c25a8bc2821b043406c8bac828f0a9c2d482490476051c0a28414828f16a400482a705060924121823b046e061c0fb85a9054e104420b86cd10ca197430e814703920edc17f841b103205fc1fb8341109229f425a886f09122f220e4c1c90efe13bc0f4822e83ef002432e85a9054e0b04141829f0a7a10442d486cd046e093426b88650c3a0924121823b03ee2f5c20e8a09096a0a3a0fbc5a90d9a08dc12684d710ca18741248243047607da160c307076e072214fc8190af505160a280e5175907de14784b513f607dc3d9886f0ea612240b98a20851f08745e18173086e199a117c22f0c6d0a0e1da8a9c83d3010c2fb81c483930c0c02187310efd002612482430b22164c0e485a90012218c2f286610fb61f9415381e916a219e42b8857510ca21f443386d1051e072400488630fb616442c985e5048607a45a8867910ce1b443f2887d0aea198411d815b0eda18dc2aa864105062f54056883a851f104440b828f0cc217942aa85570c6a277c16088491782156a147c28f0c820e3431b853d0b822f544558700851f179414f85c117aa0a3a14fc24304762f54141428f8e021c0c37088aa85071c0438186e10f6622ac5358282846331746548b9a83d31874433400990ce07a43a282e10486219400484a514de19bc14f861d14161cba004c86505c22f340f487450c3a28240e485a9049208ec153800904620a9c30e83b7075215bc44e85750e5e0d044d04231860e0c9c5058831146a1b0c18782308013090c12481c905c22f340f487450c3a28244328009054e29bc2d48a65047619bc147861d0bda17ac2ad8770851f22742ba828f10ca01d4034895f0a5e059c5d9428f858e0bc4029882915221d641db89a109de1c041a0855b12ba1ebc2df883b051e1a62252c61d123a1c542ba856f113908c6409852a801321941708bcd03d21d1430e8a09039216a4121800914ca1294255823b0492219424482310bbe01d4034852f12bd177e47382c68957054c3c844a5941627ba0f4c1c90b5209341248243047608dc437800914ca0a9c26b886509122f2449484ab094a07a4443400985c207242c985910fb2219c30e86030c8e1ec42ef86d10e460022301c249048622742ba891d14660d0c33745df8f6a1dca09ac86503d604d2170c2e1053e0cf439742e1979a090c4328a6f03ba10d44ad824d10f231fc53981c90b1e16343db85930b222ef4124823b046e1a2c4e689d513d60b8443284890b5218ac4738b5b013e026451542e1893e2ae449b840b156a1ccc00587cf17f212d42d4886f18ba210441e883917a22afc448843d14be20ac62584cb09be219c5ed861d12920b842ed8341166e32a43688abd0fb22dba170c2e103d600f40e342e18bb62f445fc87411952166c17045bd929a07142978021058e01d4037899283bb154c33741c990ca07740e482430aa629bc3374599854e1c6a2a9c29f16c107f619d885883bb07245e6824d0492090c11d823703fa21bc2a984790b3219242f288651056219c2f685eb0e8a2a1c43282a708f22b0c2b783b7060e20a42778a3500ea29bc29781dd058d166612681c90476090c0fe886f0b8a1d142c985910b32180c4324599922e1cfc4a886b10b32219c32e86d10ab229e22b7c5ed0bd6156c38186ff0ade220c4dc45598e2e1bc43dd45538e2a1aac3328663097a219443c891683fb1e5c43241c98392187443341c997be0a9c43185e50492090c11d886517ce15642ab804309fe154c0fe83a90392274c4a7830483fb218c33085e50ca615d42b688650e061b842ad841d0ec216f434c800517c2177c0ba8bad1076050c0fe822f0c712f9e43186610bca194c2ba85710ada219412482430c02056c40b8bd517822f825f2c5e50e8a1d1c3ea846b092211925f1c4ef14c1253e0b2886f068612240b9866f0882253c1878401085905960b289168f2f12240b98b5512261e5a5f0cbe10ab617044334be18e061bf42aa86b109ba0b242e0886697bf218c33085e50492090c2a7815b17be18744334bdf8ca621942ba8817123a19bc14f8b608db314f436c4bdb925e2aac36e84bf0ba21eb44338409096e2a8c31e8005049d277e4ef886697af13fc02181c497ab0354234829d0cdd2f4e3a2876110c92f3e313862511552f364358b6b10c92f2e33b8652979305cc38e4bc389de026410d8225015624b425c83c7061a0dc2251c1510945192e138826d0c952f0635983e4977f29cc432885f13aa24dc2054bbb89220c7215cc08505712ee61538b1a92c312744b084ba976f05d40b682c705ee2154164851b0a7d0e5e1cb83b70dfd2ed616a886a80072a8c00140bb871212fc4f580bb13a92ece432881b17590b865b78abc853b0a74397419d833a0b843c34b97813e18aa001c63d000629541654669937a1dfa0d9c1b30cd22e5a06fc6ab0e8d037606f80dd06b12ec624781da975f03140198010975b21940f0889903c51d1e2f289168c8b1d1c28986450d66245a3a3c7470d621f4a322c5130c8a1f425d5c2f1058e21940cf8816842f01e40538216890f2194243817313e92aee36f86e10ab6144c4a84a198dae11da48dc6b10d662aea3bcc3ab12811d2e28d8906811f02040478778879b0f343a54179896a05e448d8a188d270b1c3a686929753079c0ac81ce9747282425a8a1692b30a0c29f8958941f))) (q (ReplayFast.packedGroup 6 0x219a06dc0ad0012009435a824304761d6c380833106820edc38a87090e26217c05e80c110c2036c3ad80df10e2286c2f186b50eb621c446d88e9143605c442940db90c6219c4f488710c261b7c06d84bd03d219540ee40db90c603040128249048608dc17288e908da1a4c4bf80db01c600e449f41e98e8a21cc2e287450a3a21f20eec6530cee19e4432887114de1d14474851d10e621f20e0c65b10cd037e3f380de82e3015c3ae413f82e2002435a80bd027e217a0b8c86111a621c209fc715030e2444380411d8ab625e2056ca9910d50026056887110ce1874004886101960334121811d00122184121823b0cf60f7c0b889cc823b21bc3a28ba3023a05b4432411d858e26ac43540ad8012218406580cd10d602b44d582c6815b07745e6800910c2034443881c1054e02f41248243047604740f4800910c203441db823b048609245e680bd10e2070415381dd023a21ac1e484bb015a0c9c157832110c902b6435886703ea21c430e85e50e8a2cdc3b884b50142285c10d80ad012604fc36641f590de1be433d41e98dfe2f3c0f486f90cf507a643787450ee212d450b816d10c9047617c85e510d6217c43086e10682156c45584ff07ca0f2402b811d159e07d41db85e510d625ec09f81e883eb0be437088ab10be156c27f85e507ca1b5c36f86610efe1c0427d88670c3a212c29c87290a4606620f4c86f141e21920eec00910c2034443881c1054e02f442f866110d6247438a86ab030e2694332866312220d043978867139a187442582f90a72156c27d872908e2148c0cc41c1854e002443081c1139a218c23c8a36838326ac43541878d5625e20bfc46b11ed0596153830714c2280a0a3c5a908d61f4209fc745089e10fc0ec852b09de0b2c02f8304801321c4004886a826f1d5420e85870a9503f624e889280cb059c09f40098486002442f80c501820194015886f10ce26ac16382f9028e18742e287450d56218c2f287e7070e212c3ea86770fee03f428e8136828f29bc432413791a221f207ec5ed10c61f9c32d8bab0a062a7a03cc34111ba262c53e835680cb219c0328bcd0012217c09c88630bca0ed4153893d046e093426b80c90492090c11d861d0cb6212c43285710aea01e415382490486128c345833d0e5d01e603c82f9102e056c09b80e300862f0430089f10b521ecc3988a87030e13bc1ab817f00fa087a03cc85f076a0a9c49e82370d1601e407e8296826f217c1da884f09de03f609b808501f90196004885f0272218c2f282490476019402188670cb621940b28145021a059c20b8bad0b52051a0b2cbcd0012217c09c886310ce219432d80650086038c2f283b5046e093426b82a70492090c11d8079102e05b40ad81c1175a18040fc85a90e6213bc0f4892d091e12e20a3c1f50bcd01e65e6861d01c60ed4153893d0d1601e429785b9068229f41ef886e80f3038c25d406590ce002442f8bcd076a213c50082a713ae0924121823b046e187455f8065179a2ef439c84bf0dd60f9c00580bd13d6256c55c87cf16de04e452e892f156a1ccc3ee843d099619cc3f085d7076a213c5878a73064e25dc63f82a7127a03245fc8249048608ec0428aab189606a4277824f0bea051408684a3096e2de437784130d1623c4472834f13de2204118406581fa01944328167175a050c41d406589de01941f080a700f20d5c1a084f714fa21ba09cc3b5007e2032004c867001209341248243047619744328147051e0a9c17081f701920ea414e85e5071e0ea40648249049a219417082a70cba090c11d853d03ba29bc40b816d02b618044988139008610742278401109e02bc0b28282871f206414f894f109d0a765e6828f03ee0ea406482a710ca19740048249046e218c23c8ac310560a7c043894085070c3c21641f7851e0a9c32e8009071e07dc2f289b910c614f423c8283053d07de11b823b048609245e68147051e093443282e1071e1acc25585c50e8a2e0c539849f001610d44ad8ab90f9e2fe439c8b6f0cba18740048bbd113a1cfc3e88abf0c7e19dc24887dd0fd2175c20c81f717a2176c3f684370e3e1c0c1a0855b053a0be44e6868b13d614445df8087087a132c3398b8f174a22045ee8bf113ba13ac489861d0e8a171443282e10e7e227433b84190cba10dc38f8703068232a43e88491097231fc26b85250f2e2192292cc5d0a4a1dbc6388aac8a4b28240e4895f0036007c23244ab90ca1e5c437446583e6049a21bc6d114f110663858558882b1494455438f851e051c432865d0c3a00241268249046e1d8417082a70e8a245c5f285ed0bd6218c543855b08f22b0c37f882b050614bc14f838d810e26f2170c46b090a1192147c14710ca06ec17081dd10ca090c1248a6f051d0b8638a86ab0cca198c11784bd0ec22f4c5b1428f8a9e056c40b41478cba00242d481470fce1f643f1890b045e03244318249046e154c38a866f0efe054c4e1422f90ca187448e89790e461c7c37086df097a22743b08bd30cee17243688772828f16a432e8009049a0924121823b046e0a9c141829f010e14f4160832d028e0434277822f0806135c2d488650c3a061c3a28760845f056c5e682a70c3a090c11d852f02321ecc45581c9148e12d40ba872483ef1b5c54d41e989320e3c1ab41c9941614bc4af4187854e16ec20c84991412) (q (ReplayFast.packedGroup 6 0x22ec4358739054e2dbc2ed8b83177a2aac5e8885901ba2e0412789ff08161eb436e84cb0ce62e3c5d28a2707fe2ddc4fc840914ba2c3c54040db94aa165a05bcb2310c602dc071885b03ce243c1f983f9038902de2dc852f13c20fcc1fa84ba80f321ac3ab8b570cba03bc07380eb00f20d0437086df117616e425e86530cee02dc35581bb123a1c7c0f440b786fe219415381dd0976049c1f9830a80f325843b3406f90ce17140048757049208ec11b885f0cba219403786ab0e2a06ec252887f109a01e4332859b123a061c43580fb13521dfc25e871f10c61434280865310b6156c33b881b03ce07ac2df815506f2296416684b5057a147432781f510f901be2ed8aab086a1bac1f38ab710ce217c4ad863f14e6219432e893713aa002c3e78bf917a200243ab824d0492090c11d823716de1f74153806f05f20f6c1ea80b518fe31746548b5710d62e0c5de8739175a1fa42eb81dd016e1acc455855b0a7a09a43b840b7816e31fc5fc875711fe2afc248886b17a21fb439c8b8310ca2aac220805900aa27ac5df87ad0dba132c3398b8f174a22045138bdd07fe2fc45bb89dd081213ac55181a91116267c62540b790c6297c5458af703de010c3d684cb0ce62e3c5d28a2707fe2ddc4fc89eb02222e8c22081190922021c3e484fd0bda15dc4f8406f846e093426b88650012090c11d806f0222043c08989cd02c2058c0ae837714720c8418c886b030a0e0c0d584ef125a088c299406f886a1bac1f3800b15562adc3e7886712b618fc5b787dd0bb62fe45e880090eae0934124823b046e27ac5df87ad099619cc03783d918fe2d5c4358b83177a1ce45c787e90bae2e943f6888117ba2fc44ee815f189501be43380090eae2d5c05b82f1058e01bc004875710ce2d5c1bf8383046e093426b85db177a2dbc55584350dd60f9c55b895b0c7e2efc3d684cb0ce6002c3e787dd17f22f44124823b10d62e0c39c8b8f0fd22e942eb88810fda2f745f889dd01b6115c25c82e281b731fc0af8c4a816f00243ab886716ae176c5de8b6f155610d437583e7156e256c31f8bbf0f5a132c339800b0f9e1f745fc8bd1049a092411d823703ee08dc004875710ce2d5c2ed8bbd19522dbc55584350dd60f9c55b885f12b618fc5df87ad099619cc00587cf0fba29cc432893713aa2fe45e8824907a2238c22f845718ba07241e88c5d08ae117c471875710ce2d5c153851d1952217c432865d155617145fc8abf0dba02dc0a5884b0cee17945ab885f0cba163c282829f0b8e021c1db870b0e2e2584448860f01b60e4a0a5c14b189507264318a5f105607bc4fc8b7711e22e4444087df17ba175c3f88bf113ba13ac625899f18ce2014435891307fe18cc4e28c5118c6235c5038c7318de0fbc1f586a30b7a1d3425a8069039107de63f886b17061ce45c787e9174a175c44087ed17ba2fc44ee815f189507d63fb878883bb135c0f9848f097102be4318479015d06664328175168a078c24781f282bf21ac3ab886716ae135c654885f177e2dbc53988650cba24dc4ea8aab17f22f444e5899f0886057c628838306fa0dfc4e2824f0c660ffc5bb89f914ba206c0938abf0f4a11fc36e82270811057e3ab815518ba01bc2a1888b054e217c6378c7107de0fa41f587a70f5202dc34c81c5053e010c043866880df01d4037806912be282443584b513250556210841f08461094220802310a201d403783728297176c5de8bd110d62e0c4898739171e1fa45d285d711021fb45ee89cb17e21ff44ee899f18ce31dc5038c7318c631444e2863315620ffa09fca550e6e18f206dc5c10c1502de42f8c6f18e20fac3d387a90d320a7c043854109761edc1db81fa815f04fc43140ad8a5e257a03cc85f0cba1b8429e851f016e1d6a004c24300f22184004886f0e7a2192004c07910c2032c00486b50492090c11d886b05aa150c438874510ca0154056849102da1102056c8ff14de218a03cc0ad00120924121823b10e221ac168814b01b601e4004886b05aa21c40a587450d6a036c2f286bb0f1a0b4c2e288670c3a212c28e867710fa1c2c0aa407990be1a2c43382d505a61d1435a88ff10ca12443a385a90bca1aec3c685c5131e236430e884b0cee205c0b684a3015e016418b831500f20cc43678a3a80f30ed4153852f05fa2964071807882ab1c7c38040db8486218c06d8a6f10c9036e431847910e20024435814b0e8a1ad4169898f05a2092411b85430d1601d4037806910be268c15388670c3a219441580db0232264c25a8a0882972a64435413f9056036e40d852f007a216a056c009074a21ac06d81990796002435a8871015a1c543318665097902b642f80090d6a17ac121813f10e217b42f282370c9202b43a28a8710c624ac0fa868b02aa057c0a58a5917022e4a0ccc0db027e02b40048025049208dc0cc800905aa07720ccc861017a032c35a885f12f2219c438874510be1c54430861d0cba29fc0dd81f70c3a217c53f865d0e2a286c28082ad0efe081429c87290a4606620fbc91701be1f2443985a9092210fc5a281f70a1a14040e288cb0ab507de162877f05220a2c28e887c83eb29bc43241dd815a002435a89170fc61f6443881f500121ad41218871015a1d1406f8863122e1f8c3ec80db0e3e1c8c01280c110ce18740ee86550a3a21f20fac85f045e) (ReplayFast.packedGroup 6 0xb6401f84f0842f196c55041338266219413c8173090e085c34843bb8c0e218a081c85f0776040a047c08f05950a0e141886a885b1f6c39f442586fe265a0cbc1970d25108e43080550bb11086138826d0999107e42f8769059102460408091068a08044e7428d8bca2ce2134c865091205cc134827700aa2e2213fc27f05191056438841d0a6909a64328055091209a201ac2c7006a269a170c2d5034a0b82209c0550b6d10264388b571232278a202c4b314660b1a1ffc4c912cd0fbe479856487db124402b83bc87d31fdc3ec87d487cb219402a899a87c32e2422043d7970621ac39c87e880631a2c008c2c70ec600c400843bd90d60efc23343a586820dfc52c439d897e27541c4812313d50e3e31f8af282c321940c6816086df196c32e8b0310c50da625a8770869f1c5433143238dc214ea182c00910d90b9614e82e392260b2a107c099041e086a162c09900f6086a15ec16110c90ab615a816314b105560aa8862853b2dec4324297896a285a148c4790bca218a147cabf158d0a2e3ef8b83171d0a0e02a8485063109f625f84a0828f05cc0a341238246025c090426990ca05cc4ba424d94f62a3a104cabf04120932105c20b157e093656889b0849331bc1f6886c84871acc47740db80b210bc0f0401d90d6007400f80da838f007c00c81c684770abc435423794da217a080c85f0d321582076c10112d203b2118cacb15bd08be35a8a6480f701ec055837483f70ef41be8a5883f30cec3de40db877e036a0fbc71103eb15142b441e981322312096c86510d6121400a8019009a04b40eec681063907364c68b28839329943a041c78a5e0a8457741ab892212142e141998caa2f2a0c2c2b5106105ee25a877282c3059c0f38bac82bf00244364155807a07ac0e3414d88ee21c2010cb8312922e3c3ef89250bae22045ee87f113961ff45f889dd133e319c63b86e90b4e133c2e586c518e6318c62889c517de00845ec4147828e21920a5c6610bca194a0a3c48908810466433861d0c6d044e02b8175133504463ab8451152d043e2488058821b050c5d640ef90d62e0c19987e8816f015c248844080eb1f24248844080432ddc010406f8e02244437f4069955627e2033c215043a01ec409402b8eb20b2a010c3ff17890026438802b00121d5c01080c100ea034c03480cb10be218436b87210e0617344c180fc80c32afc21e40218012008406a885110de00ac3ab8a1910cd008601580090dae018401586d700121c844c78b470e060edc50a852900420be41ea854910dd0086004802b0dae1ad4033875704921a2c163885f00460084153882905fe218c2f28079089e2d1443389bf0829018643080cd10a221bc030869c80cf0f4c5a5402b805621c430e886680c3189c3128649001203343a688ab10d60f2405b402b849208ec03385e510c6219401581e710d6059c5d6402b8056019c2f285ed0bd6002443583bf01de21ac432886301a60024124823b046e07ac42d8bad00c202d4337806f147903be43587570d0e03ae1df8ae881b721ac1698368816312d44fd40678056035400480d310a221bc064885f0e9a1d5c1248243047608dc1d2839907420e74435806710d60e741d08399074a1d5c17c80b1016a036c05a82f910d60e741d083a50eae2e5441d88ff10ca2eb42488143122611045ac82cb00ae2bc435b868681b7218c06d86ab0df61dc421d8479107612d40a18af1054e260206dc86310e221ac3ab83d7122e219424885a910561dec220805713b2156c3b8883b096a2bc40bd81cc80cf19bc0a6815d00ce036c00f801b0eae2e5447f886502ce03aa06dc0db10c61aac37d816b112a1dc43b38479064e12d424e8a1f15c20b2c0868a5681b7245c4b7886480cf1d5c1cc83a1073a29641d280ef10d6036c297806100ce2c6c06f885a81df218c5ca88ff0922016c29740eb8922037613e883a81b7225419184910e8500ae004824d0492090c11d82370056218405e80cd01961d3443880db0bca21ac1e480b70d660374359886110d60f242f2885f0cc2194c3ab816302ba2ca40a3886b079221c44b28a59095a1a1c26b886b10ca01540f9819912b2219a06ec9cd05f202d42ad84f481b700ac43080090eae08ec05080db0bd617b434381ad139a058c0ae896510d5036e01588610142218c0668009019621c43a687570492090c11d823710d60f2405b86b308f2290406e847901421d5c0b1814d02ba29641b784b513f614bc53180da81bb1ac44e682f9101e06b206dc159081d02de065824904760f5c248843f088202d44e6806f02ba0c62015c02b10e101e62f28b50805700ac4378865095e05cc1fd886a80df058401282c6805710d45fc80090eae0934124823b046e219c03780c5017a030401589eb0e9a31746548b5718fe21ac03c89d701b608dc124800910ce01bc06280c10e9a1d5c5ab80df10ca0ed405b833d032a1a2a06dc3b501b600243ab80c501822d5c153874d0492090c11d8341067a282c53e868b096a12ec17c8195016a0854043808501c62eb441d80a30a3e050c45584ef080a1d1a06dc86b0e722dbc2ed8b83177a1bac1f3800b15562adc3e7886717a22afc4328a7312b62acc31f8ac70fba1fa42eb87ed01ba0fac6258c6f1396222c4cf89dd17e22f744408ba5171e19cc265843d15b6102c45880da81bb))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac5b785e90bc22b9c539849f0636275c25f895b08762ae4222863f15e501e603c803315ce29cc24f809b13d60e244ad843b1572111431f8af2813721a4432826d034a2b9c539849f086e02f42228aab15e62adc31f895b10d60b54134407980c200cc539849f03562dbc03c895b08760654432826d03562dbc019806100f2256c05d80bf14e6127c21d8487135e0f0455f886504da1f9c35587d509220e1c0d2895b0cb6187453988d30ca6026c33b8679060a046c122845d027e1fdc40a413f827e21bc21381730e5608ec06e411b957e2194136849104b62aac5598ac70416082456d805915a22954502852f041a08ec546811a8783218405e869a832b2b94222848715e504fe30e851d027e17145b8413f90fa04f6384858a823726141b940bf80660b741ff886a80f318741c484bf13da27ac4eb828d017a01e42c1891d09920b741e040bb94e6127c21d84510f5a26ba030c03314e6127c43281ab16de218c1f884fb08760fb40308a73093e0fc455c843b017600cc1f684fb03562dbc2f685eb07e221ac16a83ff023a275c25f8af70f5902ee31f89ae80c301844d7811b071212fc05d89ed13d6275c32e84710b0624741d682dd099202fc219411b95ee1eb2030c3f114e6127c243403394e6127c01989d7097e256c21d819514e6127c01989d7097e256c21d844300c206ac5b787e70bca196432d861d14e6127c01989d7097e256c21d8865027a242420589ed027e1d543298abf090e15fc2c184df149a132c04d811b075a16c4432874510de05cc55f85e50fce1aac246874510de21b43ab84f50a3104fe2f284b6827b00cc4eb8a7310ca21844f5840b140227fc4dd859d027a00cc539849f13ae12fc4ad843b157e121c09f84df09962b6c5638aab1565110e22884df0f5a132a0cacaf708a2137c3d684ca82ef1b4c58e411b8d56184a04dc42f14ba2aac2508ab30c862b1c2338ada80c329cc24f803313ae12fc4ad8ab908762b9c222863f15e500ce539849f10ca06ac5b780330c3a2afc221886915ce1114579848707e2256c335838913d6140c0d3818d0a8e18a45558ad3156e08c2019ca73093e00cc1f8843b00c200cc0bb886510c613ec0c683ed04be00fc0d58b6f017a09cc08d88650066218c25883ad007e097c0c683ed0cba21b40ca885b1506079c0ad89fd09e6026c1538b1f170a12743b6808707ee274405489b282371aac53f891d076a25e44368a0d0796160c1a0885b1646046c3a481e708ed01864f58389090e2bdc26f80610995140e30e8869017a127c2438abf124e2aac12f8ab714ba2b2c4ab8adf084329ec2338a8e82ef00cc431886503260fb427d842103562dbc2f585ed023a29cc24f83f1157210ec555863f1566137c2658abf158e2b6c52a8aa30ab6218c12f886d150627f4431825f09620eb401f819510b622e415384f301362c7c163893b02ee2e14356882489f729cc24f83f108762b94222848715e50476355811c884300cc539849f07e210ec4f5838915ee114426f87ad09950fb6539849f07e22ae421d8ae7088a18fc579403394e6127c01985e515ce0fb40d58b6f0066179406d86ab10ca17a42f0866b0a1207da1f6c9eb0712256c21d8ab9088a18fc57941f786360eb438a855b0e0a2b542bb8a0f03ee15a4437808712c22cda18dc6ab0e2a156c37f40db95ce29cc24f89ed086e0e24222895b15e62ae431f403394e6127c27d8ae70a0606ac5b786ab01b606ac5b787e70f9a13ec32c87cb122e21b43aa8a2510de0fb4573886914e6127c432853d09ba110c0518421095e05cc22286b9042a2bcc259848700660c6a1f6c2c910a621ac16983ec8a0727b41c4895b08762ae4222863f15e50c6e3fa895a81b706ac5b787e7122e21bc0d58b6f10ca0c6c1d683410fce1f3424884fb10d21f2c43687570eaa036c24880570779036e429841d0da60bdc35c88bb12961084257817301b50ef643582d307790c6e1a087e70f9a124450684b7076a1b8436f886b122e166c3ab875510da186c4378169057622ec02b84ef063513ee0d58b6f10d6037c35588b30eae2a6227ac439140a1d7a1c7c7cf071d136657386eb07ce29742e8843b1572111431f8af2899b2bcc222438f871e111225bc7e709571aac3e54487957218fa23bc0f3145d11c60c6825f017a249c32940cf93d60e244ad40338066068c16f80ce868f0e2437540bf868e02fa228cab9156a1cca0d5c1ab12ae0f9c005886715562adc3e787dd0c7e0fc45398a7b151e119c22843fb82e60fea228c45115bd119e5518b530c1204fa21fc2a30e6106ae43581ab08ce297452f843f10e1119e57384d908ce002c3e78aab156d119e539849e8887002c3e78aab156d10fe21f82d310da11e446c803f0886219a228cabf1595110e4ad861d071212fc4f689eb13ae0ed44258583123a233a21fc43f157210ec31f87dc887f29cc24f443d87ce10ee0058ab90f9d0e7623c8ba8835706ac37583e700162aac55b87cf0fba256c31f4185867a0612134c86b071227ac432805507920e7434141ab95561efc438886b071227ac52e803f14be21945398055093e2adc3e784d90fba2b9c55f8269159621bc56f8745161e0c741da8685035510de00587cf15562ada061c343018510d625a8954885f099c12f864c84f30b7c13c42d9940216844ff42798756) (q (ReplayFast.packedGroup 6 0x5c442f879510ce021c32e80c70442219414e82cd05c505c61638a1b02e2219c12186b310ea15f4380414982920be425188ab09de1a2439682cb00521d720a4c8e9013e0aa44c940e1854e11ac16a875707b61d343c9809f13ce1e5442f8867010e020432e88650552264c25380b106c20edc2c4804303720c0c250812703e213ba059c15705aa003c0178871048a08f4182846501661d5c3a6809f067e279c3ca8907108e020410a821b132603841a88be28167055c153846b05aa003c0178871048a0c14232874502fa11940178157118621c43a282a708d60b54122823d09821314433861d14fa211c2dd8865016608740f08b2f029206240c189c90d2905f6474809f067e279c3ca8a7d0172211c040899306a21a520b8c02f048a218c537886482af003c0d7802f10e2091411e88c309821314182815702e205f40ca825b005e21c412281af060a230c007823d02ae05c426284c102fa065443384650c3a2cdc411875b0e461c7c0e0838710ca05b44228a6f03c2056c30885e50775096e4318a6f10c906563c9885f0d5625e20bec8d30eae1d3404f833f13ce211c154899282e30d040b883db0e9a1e4c12d879482e30d0417282f90ab605f40b8819485cb23a43c9879504b7021c040856710c62194409812682fb218c537886482af21940d7802f001e219c12d817d035e0c1401784c50982230c1228871001e219c15788d304720d040fd815707b61d343c9809f0f2a217c29680870cba159c2a6886300862bfa0abc1af055e00bc43881f707960d041828245001e219c232861d08120dfc15286ab08ee1c0442f83b70f2610941af8845093a055a0bec46510e218741bf82a5055e234c53e8b8714b20cfc3a685bb02fa118c19042e1858e1d345a64157810e055a12dc453005d003e0078866837311ac173400f801a003c0d58864801f217c32e802f10e2187423281b914fa0c1417582f113ca091411e88c309821314432848500a6276c0ec82a904b6003c17088830ada212a170c8710c3a29f4204851b108e12fc18e400f860a2194007800d006a218a0dcc465005e21c400782f1001a279411e88c3060a1b842ad851b10ca1214029844102ea26fc01a8862805f0c140dc88c7040207fc2328867040623a40288763005e2794438824110ca121402989db0e8a0764220865706de02e42e2851d0a5e084c108899306822cdc53e88270fae217c021825b0b22164c26588630bca22445cf425b90be010c40c838d01350146430805108e506e618281b9084621920dcc1b900fe217c43882f7060a0cfc3ca80870102096c23588670cba0b54153829f0b1a163c0d7846510ca12140d2826d05ca0b360028689059a16fc455425b90ce217c32e81af094a158a0dcc9e5060a251c1708763058e06e44f282e1058e0bc43b1894708ca219c438861d08120c14432848504da014c4ed8745088207640ba85310d0e2a1c25f831c8373218c432848504da014c4ed81b904b5132e182803510c912fe27782a705ea026425d809304310b861ed82e110c910fe193843e894324b4181422d8132129c116821a837306e432b42e7864e0a8c18141af93ca13240d783db128906be235886505ce12145a7402f835e00ba23bc7150e01119643784af07f621921f0c2030a6a219a1d1c2a3112909d613a880b14e609f21c5c3e110c90dd655583e7157e2baa162c03b109d006600c84c9017e219a154c46510c9006600c886683bb219402a827303b104fe43089eb126e134a087ca8f111208ea052c5d5162221b200cc477071602942f2886910ca09b43a285e914221aa447f82030bc2240c19d8491053a21ac1df88650e8a0e8c2ad813f0ed612d416280eb0032013408781dd024d05de1df8019055e07e2052c4770bca21a4432826d0986131c2f085e9071621ac3a2854902ee0efc19d84cb096a029419d87e710ca09b43a28087075212fc35587d2814b128435588ff09221df425f886d014a156c54381fd024e07cc1ba836101460aa434684dd0a25132e23b85e10bd21d142ad80ba897f2194248886d0b7211961c1837f08c912861d584a089632be442f44a1876e23d224fc71f0e121c12246c6d10b921dca243caeb11120b5a23bc745096d11c6430827712d511be24884850fa111460f581e701d50f96432827307c911161d2863e888709f4575443b80aa11ba1fdc3fb10dd10de43781730a3108ee11d880b14e6225a1c7c7bf071d10ce1c483a50f9e18fc2664179908205e21cdc3470735109e5d3888088272e9c524440b974e1c9a202cba514910a2e4a4828a87ff25245c843ef8ce60a2a1f6cadd09950f9e56e8ac8879b127c55c400b893e002a1e0c3e7156d0e961f38ab887130f9c00542d7925e1b72146c92f156909d625f84e484d312fc375423b87121392034c4db00d104ee09d8404842f1d2c438417f87a205fa106c4db13f1082e17383fe8413104c43241f78dae0e920f4c6d703d1071e4168960836709d41e641ab85ae2eba0cac1b5036504fe50c887082371b5c46240db842e21a205fc28d10d102ee518887081370fbc42f4079855e071a030c7e50e2e19d2019c0330e8a1d5c432876110d500ce019886503562dbc03080790f8e17a42f0838b0bca036c434809b0bba032426484d904a603fc1c484bf04ce27ac4eb850903ed026e03080790bca) (ReplayFast.packedGroup 6 0x21ac15d8b1681b30d0419e833f01b206840dc87c510d903664378b37093a01ba057c00510e20cfc19e818f06820cec138865d00ae14ac30681e3092221bc057834106761aac4bc40af81160ed44d083b70afa1bfc43581d305ee122c291874501721ca405785390efd022e4368341067605b40dc882901161ad437e408b879615f443080a10ea101be43682a70f8a0b82002c005075201bc355887100de00141db8665069e1c042be83cb04e2015c45a886d001212f459a406f90e20394037886b03a61ad400283b507660ebc06c881b117a079c1db82710cba015c3e0814710de1d14483874510d6015c4ce899310c202642b884ef0efe2eec057406f81ca00141d983af01b20edc0378701079615f4430811f10de21c4430870107961bfc04586630dbe073425e886b055e2cd4409830501e5047e0f381eb02de1e2a079c0971145039606c8005075e0ecc3e081e703d60edc07287c710d62cd4007886c81cb01bc38083cb0e8221aa06cc005076e09c402b80d901ca0464355852b0c1a124443787f301e60e441cc887110de09c402b87450f9206fc2ad87050afa22d2079c0d901ca015c13881190c1a21bc29584910d5600141db808b10e1039602b827105ee21aa06cc86d000a0ed41d483b704e2197402b887100ee14ac306849110de0364138805705ee21aa06cc08b0e8a1ac40e9886b015e1dfc3c185710a7a12f459a800908e502be0ea80e5092a2aa423e408b8e8a1bfc3e487f3037e156a03bc19301e50016436865d011606f4057881b023e127445e81d5008611e415385b911f61db40ad85f9038a0dfc03b8813000a0ccc4c4829f15022364435407790e209c40498077093a24d421a886f0432036436a411f86c20a9c43640af823221c4057808b03aa06f413880570c1a14ac43784910e8a0394073847d0a2a13b424a411994ee03ce0c68b3481cf1afc57a40e58bfa170a057c27100ae0bdc435408b90e20464138865d00ae0d4c043808b037e02bc0af849d0eda0a14140855b01ce03cc3b3811f083a15e426e40af80ae09c404581930c1a21bc32381bf0cba0d4c043887102320a2443682a701b2088406d85eb0e8a02bc2ad80f90ee213f416182050ae2125c33f867c81b3021c24e8a7d03021db2045c65d06a6021c06c815f093a0d5459a814510da11e4004808b1026001419984fd007e04e417e88d910d5036659a818d0cba0d4c0a2887104e2015c306852b03c621bc3a2849115fa021c43682a70012022c1c687c910d61ad45dc8afb02720b2c3c180d901ca1bc420b86ad081d0e36436845b08ae29842a884a901ca2c22045c08700ae22ec03b808b09fa15c4302435386a6206c2dc886c86a721c40e3827100ae0d4c0c9860d10de2cdc36f86e109790d4e438827100ae2cd40c6860d0a5621bc248835304e2015c17b886a86a71d14436886b0e8616e45dc87590a5d0a1e56a8b3a8503021c144878309fa1c2c102857105020d4c143437f807e261a1b7c86b05760f2458b435d889e0c72095c71504e2015c2a685690ae2218409580bd023d0d4e24b80050a42204c249808b0b5d057e40d8119051209c432e805706ba0d84353808705421e0c27e88130e1608142b88281025e047c2d7815f0b662cd429181bf092d0cce1028a7485ef06442db4181850a156a0a2c71504e2015c043854d0ad2039c0798571023d04660a2827100ae19744368479054e0bdc43881190326056c2f888090eb214ba0a2c05704e22cd40a2886f06660bdc153886c828b05143ab827100ae060459a827100ae237c438818d0cba21b4153800907b60f6417b819d10360b1c460852b08aa04640ad836f06a612cc3ca436f90da12ec2078087010603942a685510a5d06064358b35031a21b415382f7103614ac248874317721d64297414584e2015c59a887110d61d140c6865d10da11e4153811905ee056c1c1837f06fa206c20b84110a56051424d848f08de060416585fb04ba055208cc6390232021c4b1433390ca063440d860c85ef197411083f7093a18d2178c2d310d50bae0048a9285cf2b0c10d8b1a85cb1d5c53b84610f910b8e23588eb05221f2a166c6cf10390a3e5558ab3051d0b162d187b70b560ff2154c7390fd5096e5638374847b0a9c184422186c2226c1ad885f010e0edc32e8782814f029c5ce421b8d6a0edc1ca86fe80db07ac026806c83eb19740fa41e189de08b44964103810e157408141db876a071a0e0cbc5178e1e645de870d16dd06e619f8a3e836712b40d941958906288a0c4c73910d5060e199886a82fb0b2c2778171875a0b120abc2bb095e0f24522414983521ffc37b837b0e6a1ba463b8c6718ba1a4416582b1158903862138b83171500a602f802903b502ce0d582c68103021c476400f860a003c2118864805f11ac530872d076e2c2a007c00f090a2192007c871001e1874433400f805e21c42328245001e02cc36783410e8a0a9c4f280e1013207a41c180b112be1ee404082c7043e2192070c157005e230c0d78305098a130411e824510e2003c05986cf06821b5c37080e108d60b540a4802f10e211940ab88c3060a1314260823d048a003c05986cf06821b5c070874508d60b54058897b005e21c42328157118606bc18284c5098208f4122800f01661b3c1a086d70dc21b7c070846b05aa27941db83b510be))) (q (ReplayFast.packedGroup 6 0x1aac25588730fc604f424641998c3a066209ec71f0279072643689d704d2297c13a83a510c607bc539827d15da1ccc2f585ed0ab607143a28001170621ac2e283890f9e2fe442f8c7f17a22afc08a84df07ae2cac5de85db025a175c355875b0fda1bfc43985810e3e15cc38989eb0d42280403484e31952312c4e58923155617d20e2c86b10de12bc1fd886c800321ac000836f10c100060008aa710bd06fe2488aae837b18245ed41af905a0b3441c850e831f2d0413a4145977a176c273412d807e0ed4153813911b22a02002c65d107e0004002865d00ae194453f81a7028d019e43885930b221232004cb5b03f10006435814510e2001432e80010c3a19440d7886c800321c430e865d037a0014328826d0ca6069c02b884b10c61d6443781bf025a17ac43581450012000411c886310e206ec3a2861d0cba1c54355851d0b8a1a1c43988fd01d611440c7400190e21874437812d034e17ac43587450d5621cc1df83050d5621c430e865d04da1d640bb81bb0e8a0cec56a851d0ab617143438905096228b40758087083e23e41a4800113e6019a0dec8710c3a001432e886b08460c14328414590e2187400480050cba194c0df81450239068634b8374811f0774047418f90da2c8c42d80430efd062662e886f03120ce4347418194f6043a097c6cb025d05c6637824903520fac51a40e5957e03920b7c28d11122bb20afc2d3065a05c20a5c347088a04540f7886314ba0a3408b400990e2002443780050cba015c30e8653037e187432e85d310d60b4c32981a7107e05142f287450172218c3ac833b077e1a1c4368291039102be0f282ca801321bc002814510e218743a28a7f081206fc1c9849d10da21ac002861d0296218c32e865114fe069c02b826d0eb200241488145037e156c15382e7084614bc05786b5115604e429e8a670ad60a7a057c6ff0dfa1e3c1db89bd0ae60cfc19e8087015e00d4185816d071504565768114828b18642f58a7e81e72b1c0794005800a1874438412f8d8e0ea41538b730f05019e163818f02da019c0f1412d8bd61522095c8e5082504a605485b8823f2aac55940a38e8a1974549824b0bca0be40b68b2500ea028c53388aa822b2afc563811507d901ce03982c68233138c15441138d6a150c0b6807481e7290c2338374806f2afc01b408d96ee0232072caed04b503864f6857f13d503660c9818d0c9902be01f8818812f21bc25783fa811b0ffc070403795562214057402599522ef45e28b7f1895002e43886d31655001643880e518fe0094355886b0e722e0c539800b000a218c02b827114ba074c06c857f019e0f343e78b6f12ae11143ee87e913d6225c2bc857d0ae219dc33c865d15260c142f286b10d6a299c20e82c905f2170429f808d02ea21b4654891b177a025c2ed82a70bae00dc12581a3048206e441d80f710de3174216821717a21fb420c80f30df62fe408985410f6e045c52787eb17ba2fc44ee84eb1116267c6254113854e18c4288849d076a24f442c811281e71c0c4d08b3a806f197454983050bca051c220886f089e11bc21682170a3a0b043f2887d065e0c34188870b069600dc1c280f2822f2afc5638b3307da119c08acaab15d5044e115863881ef0a54315809f129503ce0dc8a5881cb015c138800510c600940e980d90af221ac32e8a930d6a1f0c4cd8113090a059c0968531063a14bc455868709de1b6444180990682264a06cc86b0cba2a4c1828472815f0dd42338a42812f2aac5594037806e1dda046c20710c6215435e4025800a218c138865d00ae009443885e51526023443682eb054e02bc33c86770ae215f404b80df122e1d1428e85a910d623fc44884910e1603ec38083a915aa0efc4e982ff074e171c12584c7098603dc49c81f30a5502be32e800510c621b4175827100ae11cc435409790da21bc25783fb10d50236002865d10c62a4c436800f10d5022e03f80b281130b741d48810804b1c44012857d0e0a1b3c438402590da09c400288630e2221845be865d00ae0bac45a400581121aac04480050e22151402b808d004a0d0404586ff079615f41d08861022a116420a4025800a0224012857d12a621c2012c0770112001438882710cba015c4308b7d10e210244f18b5712a621bc25a86e70eae0094218860c811b19740df850102562cd2045c3410e0902260028711011215c42bc81f508b206f420a40898232001438882710cba015c430808916fa21c4204853513c61b3c4378757096a21b4382860d0c2e00944094089800a1c44044805703a6125c290827b011621b4430886b079209c432e847d05d622d2045c86110d60f2438888a71085022610281d503e900964308271012e2a941e7812f11a90016138865d00ae001419d8341015e03cc01283b513420edc10d83cb0afa1bfc567886110d6074c409848b089a025c2908305136a09ec59a812f0efe07542f9847c804b02bc0f3800506820cf419f82710cba015c43682a708f2009435a88290272225443582c709de0be4455853d11060a7c0518579025e045a012c0050682015c138887101b221b423c80af067e0cf419d88dd0dfa0f2c2be8861004a15f443083cb01c900964378b370e8a02e40e38a0b011612d445388b50142215c1b880891026023409482af05de009417640f386820cec355897881cb) (q (ReplayFast.packedGroup 6 0x293c3f58bdd17e227742758ca91896267c633880508f631dc03b81a881b321ac0048863154e002c2ed8bd1177a2e0c06f80330e721fa42eb87ed16de17943a2842d0c3a196c52e8a7304fa194c33c895704ea0e9431f8abf03322fe463f8aab195214745598117149e1fac5ee8bf113ba13ac625899f124231444e28633119206f416c848d0da2224453c86bb0de21d9a03bc0851176076c052405b809a00ec196811306ba0c0201ac09710d9002e2f2861d0cb6194c33c8199105a002c3a2842d1286074c0d788390e3e172444887748017025c43640098c3a002c32e80d900b6002c4b98035067621ac1df861d057a00243a0852f10de12d421a87450d3e12742cc886c80b700d4435801700b6079400486f480b7016c4358017006a0024437874500162e842f685eb0676197430e80f10d5621b43e98a87081204ba01ac00b10d618740878b3514fe0c1421181990cf2070c3a2803503761d0c09e81e2806b002c32e861d107e01dc435810f166a0c1421182bd03861d140f2852f14fe19e402d840910da0a9c01a84b502f612bc0588a0b104e0d6c1b0874f010e0edc1d787c10a222eb403381750fee1cfc15f8784806b2fe42ed8bd1170621ac39c805b13aa09a40f7800b0c3a043c59a8305084629cc53d8a8f074a18fc1c487cf16de1f743f481c300ee1d140f28409177a175c3f6865d107e0af462589cb10da0a9c654852f126e31fc01a800b0cba187441f807710d6043c59a830508460af40e1874503ca14bc53f867903321ad43e487f703ce1d044c98317013e044a01ac1f507960f244f584d30296293c3f58bdd17e227744cf8149013207a44c9876713420cfc19e81c7006a05b442b41f58a5e0de419f833d006a05b40ff8b2f042a13bc1b6832083cf029407d870b0da107965ad8491089e1f243a1822e838721ac04b886c821f002c32e861d107e01dc5fc805b13aa09a41c485db03de2e0c4358c7f17a217ac2f285ed023a297c1f88a73057a156c5b7827d074a1ce457687cf0e661f743f4810f01e214bc6548b2b177a21b46258abf022a175c1538ac7149e1fb43f589cb17ba2fc44ee899f029224845518c51138a18cc4648b2d15562baa087c09710d903c62f585ed0ab600f4196886d17720a9c148821b0605016e005865d10d6187406c883f057a043c004886f0e8a016c30e800b0cba21ac06c85e5107e0af4087800910de17b42f580f10385016e02d886c838721ac096886c80130efc24482bb0011043e30e800b10d62a9c087889d033219e40e1874503ca06ec3a1813d03c50796435812d10d9078e3fb848c838721ac04b886c821f002c43585eb0bda0c6c096886c80b704b43a1849116b6016c41082bc80b70eac19d80eb021e12d434f88ba801707943a2885f10d621b4096800b0e8612440fa82e907560cec30e8aa7085e2b54325847903ce037c0f188bb03fa062c02d810f02b200fc0e141fd96460af4087405b90be0eac1df803900b60ad427841f590d6217c55381e50b8a002c0cc87450c3a21b409684ab027a1f8c3ec848c83cb21ac04b886c81e31d141d5833b10d62a9c30e855b0d561714343887308a2127c2048b3710da127436881fd01e222ec32a8899107e049a005c5e50326217c435800b03ca071443641e590d6217c0f28745007e0ed40c985ed0bca17ac553861d0b8a156c59b886d03b604b41538291010a020c09e86ab10e6278427786d10612207c2a1896d1609079604b886c801717b42f5800b03c901b6277806d0595079e3a287430fee187441682cd0d9e06643ce84ab0e3e1f8c2e4401d855e00720f2c86b0ec21d5c5ab41e387560cec22881eb03ce02c415c810e81c316b404d40a586821d9a002c25f007e0e72000c0050001015e4b98146800b1874002886a8003187442f800101c2196c2f28b390ff6015c125819f034611a443582d3075a2cea02bc0e10bca2ce442f8001014a09b402b81bf10d60b4c1df89670032091456781d510da077e1d5833b117605f20eac16716ea078a0dfc61d081103c61d5833b10c622ec0df826704be03c4087816703ce25c20dfc33b075622ec591810f0d5606fa078c88f04ca098c1df833b16b6123c23f83dd12722964078830d00d906fe431816703ce27840df81de821f05dc16540e190c6000442f861d01c2099c06c810f10d621b40e2c2d306760eb443184791176278415388ae821f1874431885f01c210bc2f685eb014a1d144cc40e190be218c01f8001075a02943a28057038a0bc4417810f03160384278886b077e0ad418c8491164e1d0c185410f83aa000402b810f10d90756052861d08110716000886300ae064c0e2810f10d907264f58068821f0cec42f8863007e0eb45458b23073a2a0c0878279121e20bc1fc829909e107162f685eb00160292087c863106a216a052c86f0002015c05240e190be0eb414d84f0814b21ac24483bc800321b40e28001039221ac06f873913ae09a430e884b01c229cc53d810f074a18fc1c487cf0ae22804269816f022e137c1eb8b8316de293c5808bd10bca06642be86790e8a10b40e985db0fda2ef43f58bdd17e22fe44ee84eb10be2afc0968a5d037a232431989c518fe32a405241bd837a01a20e9c6cf035e1c0a0e4c86d10de12bc1fd886a838b21b400081c903320714435861d10c6217c3a285c5025a) (ReplayFast.packedGroup 6 0x1bfc08e83b7137a0a9c037806b0f1d012e35886b30f8e292c59a4001800221c2024cb4909dd00d652e827c80431a445aa4017813201ec10c400b877e0b4c50e40098c3217ac59a400190da002c435800910c6196c2f280170e8a10b41698021006a0cec42f8973077e000430e80df05d62cd453f8423143a092c33c867707520a9c121810f015a03c403a40358e8a187441682cd107a217c2f2865b05d629fc36788d500c2108c33b85930f75008616980210bca1d1425b40218c3a179432d864d04da00740df81df12ce059c122824b021a20ea00bc09710d9002e4368a7310d60024431803501be1ce45b785e50e8a10b400b865b0c3a20fc5fc8a5d12ae0e245c18c7f17a20bac211864d0ca6002c33c824b0482067c0d18bbd0372176c02489370096015402681d113d6033c5428897074a18fc08a87cf0fba0f5c52785d70fd61fb45ee8bf113ba13ac02d83b5076e2754063808100ae01a419c80f718ba0084625405b8012218c32d861d107e005c2f2886b05d6108c3268241006a075c41d824b113212e402680010092090c06f800b054e067c0d181b9046a135c329867903321d1421680f100b6028c0568313061e0cac277891f14b1012e024800910c621ac01a80df0c3a196c175842300160a9c00b85e50c9a067c0d181b9046a092c26b82410ca619e43a2842d107e01dc004886310d6187432d82eb084600040248243126e00d406f800b054e176c00b85e50c9a067c0d181b9177a0904125865314ba255c5398a7b16de1d1441f8bf9071231fc5e8801516a60cb454783a50c7e312c3e787dd014a0ed41db89d5018e09f419c811500ae03dc1ae8c5d0582008402581c8814b037c19682a70372179430e865b05d6108c3298679033219343a2842d107e029435a82d10a861f2435d82e301161e5424882fd010e00a440c8bb70b261b7c3dd407780ee0ed41db808100ae036427782f305ea059c41d82230452050c5d884a081b32eec1ae87d105821f9403340778012218c435861d0cb60bac21180010092090c01a80df00160a9c00b85e50c9a067c0d181b9046a092c26b82410e8a20fc078805b014a13bc0b3883b044608a40a18bb11259016e30e865b05d6108c2f286530cf206643268745085a1ad416885430d76022c3ca8057010e1c2c36887bb13be156a02bc6b50a861c043ca857514a10126004886310d600d406f861d0cb60bac211800b054e005c2f2864d033e068c0dc82350496135c1208745107e217c4eb807f076a22ec0458543056a24f406c89eb00aa0f24050812112ca015c1558acf095a0cac0928532806b025c436401790da187403b886b0012218c2f28b35060a108c0cc8a7f0cf2002c01a8745085a016c00b80df0e722dbc2ed8bbd14e6196c41f8bf914ba255c1c48b8318fe2f44153804900aa226402989eb019e225c08f83a50c7e045c3e784df07ae293c2eb87eb0fda2f745f889dd09d603e409383b5076e031c040812f0bb631fc5e8829d048a12cc65483df022504be2978ca91896267c0a4412790d60024431865b0c3a20fc2f28b35060a108c01a80df0092226402980f90bb62f445de8a5d12ae015406783a50c7e0e243e78a7313d6225c08f811709be0f5c2eb87ed0e722dbc5c18a4f0fd62f745f884eb054e1d142168a7f0cf20004121819901e201d405180ac8227312c0c440f985a20c5418b84b314b20a7429740ad854e1d144318165109e0c1c3588419008623ac30085890b8220da051c1a918fe01fc6548c4b133e1ffc23d8c7718ce317415d84af0d222144511407591320c9c189830f065613bc0938a59053a07c412286d509ae0d9a024c00910c621ac2f2861d166a0c14211803501be0a9c3a2842d14fe19e400082430332196c41f80750012218c43585e50c3a2cd4182803501be0a9c3a2865b107e01fc0d5811300ae01241a08847076a0a9c2f2861d166a196c41f8341067a23740dc8a7d09660d5c05180f904a101261da88bb009101d6056800910c61d1432d861d107e179443586b5022601d404f817502ce14c42978687132502b608783b7010201241ae8bbb05821f442c987e5091902063a2861d0036017c21a80b1104e019c04080ac821f0a9c0788049014903c651a80b100bd02961ae830680bf02641c1899280b70d0405281e70da2106438f870280af0d743984049865613bc0b381d903aa2eb42478311061a091436a81f114b2135c1ee40178012218c43585e50c3a01dc59a8305084600d406f874500160004121865b107e2974026805718ba005c03f83b500b5005e625886d0bb62f445de8015002e255c5398a7b16a62a3c1d285e50c7e037c5b783890f9e1f7407785d70fda1ce45c189d504fa045452787eb17ba2fc45fc89dd09d6267c6338805065a1d1449b861d166a0c1453f865b18fe0a9c02f83b7018e0ce463b86e90b4e0dec2e586c518e6318c62889c50c66232403489eb079202842c18121009204c4380870302ea03c4476405f8bca043c35a87c905c6124417e805f0cad043e1ae841a81e314c413f407790d6217c4eb803500ee01544f580d910d901de436800910c6196c30e886b10be2a9c41f814718ba1794326800b00fe00d43a280df076a016c2ed8bd1177a2e0c01987390fd2175c3f68b6f14ba275c539827d12ae09d41d2863f17f231fc5558ab3022e)))) (q (q (ReplayFast.packedGroup 6 0x2f6427484eb0ffa03b41bd80df0dd231dc5298c4a80fb00a4434887110c6005c43585db177a00443ab8a5d15ce00ec03e845d0c2a035c43683d9011501f65fc8871070e29cc07a8bd112ae23fc25b8b830ff217a42f0855b063602ec37f89d710721c2413a827d138210cc22280e515e60a2c05685d701ee01e645089dd09d602fa01dc0c907560cec00c8286802f21b404b886a802321b408a8863002e047c008802910d221c413687450d9e02ec41c883d096a14d4101891b105a21ac50986ff122a1c1c38786e5018e040c045816d0946205c41d8b2f0172056c16a88ff0fee1724293863b0c5d004608f811510c621ac01d801080af1b7c3708a1b11d206d40b6807c807721c437086df0a2600a4434800d018e00ec24282d504da01fc045816d14362c4c5108bc0807721c41a083b51176040c063802910d2003437086df0a261d1425b810505f22aec45588eb11fe00ec248805701ba12cc1658817080601e206ec26d053a076402984b2817f02ec63f88ff0f021dbc62e8c710ffa03b41bd80df0dd231dc5298c4a802300a4434811f10e2005c3a280bb00fe21ac1368839107a12d45de80f517a22fe408a886315ce00cc00680c7076a040c00884b302da205c2518b2f042a285c0ad84ef13d603bc2eb81250e8a218c3f383870d561bfc5d687090d821b2430885ff0a4e1fdc439836b090a0b543d080bf01b9049605c86b505aa23fc63f873917062aac52e8957078208ec31f8af316de293c3f588630f021dbc5398c5d18e2225c01b8122817313bc49e80b90595048e62588c90239047e3b0886a81ff178455d401790e2005c3a2876110d5005e014886901920454431887110d60efc169811f04da1d84367853512360f8407a80bb01fe1b6c25a839f003223fc00e801709220a740be411f85a600a4434800d077e0eb40648871023e154c0058123003204140af801d059605442598816824721bc15d848902d20c9421c8078823f0cec45d40b3816621aa08ac02910d2067c082c02910d221ac063808a82070a9c43640f590e21b5c3a2814c809f1fb402740c381be0dea05fc86b055e0b3c1b28320817321ac15782a3087e0c842008363059d01160c0824d13d6093c1398044816f06dc44640ab823e09d2054cc7f0dd1028e1148048813b31dc3764083957e1114210823080fb02dc30d40718e1e19b4419404f9396045201cc50b038100a60148b6b10d500a6000802910e2187405c40298052218c436800110de013c03e875707a223841ea83d310e21b5c30e87670176209c25a817310d6122409684290d56234c07a849f05622454174807100720b2c40980a302b20fd40e5819305ca066425582930b0901c606184f300e101f63b0886a80e302140948104809f2a9c4354029800221c4014861d017100a6438861d00021b5c32d886d10de21ac014875707a61ab445484b5017e20fc0b988e70966214410a83b5054e020c0388358805321bc4358489000221c430e86d70cb621b405f82eb109609c40b988e700fa126c42484af0a6e10ac09983b5056e100c259871d0f2200a402c82c7046a013a03ec86f024605cc438861d109609c4436865b05d602fc435848900021c8436b807d10e21874437812310da02fc425827110d6239c1a184b3091205cc00086d70e42196c175809d095e1c7203eca15168e263c38186b5076e0a9c49e84370d2202141ab807d015602a435784f7096a08cc4d68103026d02760af802900b227d43558a2d0139048e553886a823f2224126403b80760cb417e408184762224040411d978a03ca08ac8a10229046640081070b6a317207ecc5101f903ce07b8bd9139603cc08ac7fd13ba03b4529837b18ee045208bc7fd14a603b463b84cf022b1ba406f411397de1382087c80318e904362ea87fe821317546344107933e1ffa07ec99f18d103de5ee87ee81e72f745f940f187121f3a076cca90ded038665487aa81bf32a439a408f8196023a06dc48d10e100462a1801081b32d0c0f24005831a001201bc03710cd007e00f8176803b007443540cf8c460c8a063c2d10309003600681aa815b046443540a584ea0a3201cc86305d200e45ad83ab14ee062c21784f081471d5c42880fd068a103204ec235020d02061cd8a8e80f711e411e407783fe0f54537407583da2eb2039cb6d0b4a0b12035c85f0a0e038202dcbb3167d013e041810880230614059400f809e0672004c33d067e0042000c86d00120004007886a80af21b40a0890e808b0f2402a81228047027421d4009801221b404b886a8013016c000886d10c611b40c8805700d605cc257848310e218740048075007e0b6c1da8045163210bc325887b01da2a54011807280eb01ec438406b87a212bc15984390329015e43880bf00020024431886d01020024436887100ae01dc000886f00d601d2040cbb5027101ee30e840880ef21b443580010012218c0c8886f10e201ac0e240758c3a207c2e28045027a1aac3a2864d0a3a0fa432f887c80df2eb41dc83b103d901ae30e840880b7036c438405780122a9c435404b84d229ec0c784d302de03ca004c86d00121194435400990d6002406d887080130004242885f0cba218c0c888710c3a174c138813510e21874204865d0ba609c459a800900961d142f683930ab612743b8886d096a279415e80eb0a5e) (q (ReplayFast.packedGroup 6 0x21c40ff80150682046c45d84ad094e084c037400990d621c40048745012d002600e886b001a04b4014886904da097c0c68871001202f406280c110c2234c008802502c22c8c1a0812d117214bc15782a516ca07dc0fd849909360f2c1e3858b03da0edc42d80e306bd0046435801d001200340968871005221a405e886111a6025c4f58347018203145c186ab177a2fe412f818d03de2b9c05d86ff030e2e1c25a883d10721c4c4eb8011012e21c405d8abf107220f425a85db17a20d1c355826d031a07bc53982bd049a060c222843315e61fa42eb87ed004e004c0b681ff032e21cc2cf804b015a01e2013c6ab037223a43a088ff174212da008ca5f164609d40d4844508662bcc1eb85d7004e004c03b816d03fe31740cb8c7f10e6167c55584d1014a068405680111895009e13681b902c21d02012c6df0dc21aac3f3888d0a26015c3ea400990d6003409686ab005221a4136825f031a21c4493825903fe080404b80f5006200241a086e10dbe223415e8b23117214bc1578b6503ee009c0fd83730932126c1e3821100e9002600e886b001a04b4355802910d221c412f818d124e09b412c81ff0402025c07a803110e631fc5558b83177a2fe457389ad166e1bfc55f883d104e312c38a870913ae09a41e080f10d4208c457984df07ae175c0198bbd005221a4006818d04da2aac435812d003a1aac37f871513ae09a41e0825f04b22afc43889ad107a249c59b88270e1207fc100803110e61a8411880f115ce2bcc26f83d70bae312c129839714fa07bc47f8a7300121e0447388e911fd00261268c5d15662b1c014886904da21ac006818d057a21c441e801d01ea097c12c81ff17062ef45fc8ae709221fdc3b78b5b0d4231c44878a43001202b4012403394be2c8c13a81a915662b1c52180ad0022317401088e710a100c64f28030804f0da40588b64803b00a4434826d001a097c0c688ad10d60ba425982b5077e21c400e812d007603d4591816103f1007604b886a802b005400d80850ef2245437f88bb0e2a0072012cc7f0021007602381b8802f041c5c6401197a2176c027400d801a005c008875714ba255c431887100522b9c434801d157e009c1018623004a31fc4358b8301ea1b3c48d891517a202ec47f8c4b096a20f441c84910fee1dbc3be878114e631c405b8c5d00661ce408189130fd200e4436826d0676259c075805f0986131c0b3829d14c6019441d81a7009202e201ccbf90dfe1c44383870f13ae1a844e0827504fa11140728af31192138c2028b01155603cc5758038804f00443ab85350019009622e8614803b003400b80110eae218c438802910d21ad422f826d00fe009c43585350d9e2b5448a86ff11fe188c05d8a130dc612443be868d0206150c46c8a110a2602d40888a2105fa01045e0400d802221c40148869008a21ac35986b11422003408183b504da00743ab834111ba06e4356884706ae0be40d68087132a22aa00ec86d14ba255c022802910d221c4431801710d61aac55583c1001a0044359807f10a231743a68c7f01ea2f442ed8bbd00662e0c39c87e90bae1fb435a83b5020624f455f86b114222dbc3ab8ae7117605c4012886b002e00a44348871008a1acc13686b50d560ed4081893d0d62284407a80110eae1bec1df8967003a2cdc42387410986131c0a7816707020df40f9847503621a9411f8bac804b2fe403e84b50116156c17c80b314e60574041896515e627ac527823b112e1fac01b80248117176c5de86ad189610944e58a050ffa08c40768af306f6293c2f780de80fb0f045de887100662e0c3f485d716de02ec50488cd049e28145398231049a2bcc5598a4f158e1fac521802591920092024c3f3093201241834045802200a4434886b00fe0034022874d10d901164368bbd10e201f4019886b0e72005c014886910c62e0c3f485d700221d5c47f8a7318fe022c5fc800d16de03d45e8807f14ba255c5738851155631741e080450682058c0dc80bb096602d43b78297010631c44f58af30476225c52780370fd6048a022c04514ba255c03e8aab078200a4434886b001a004403f885118ba005c438886301ea2f442ed8bbd00661ce45c187e90bae1fb45398c7f01162fe41da810316de09b457380bf127a05c462589cb0ffa03b41bd80df0dd231dc52989dd11421fac527808315e502fe3ab88ff092203d42a180b500b203e422040b98222103a022ca5d12ae01f455583c1005221a4435800d002201fc4288c5d01722ef443880330e72005c4318b830fd2175c3ab88ff14e631fc0458bf9076a040c07a8bd115ce069c0cf82471296009c08881b902ba24f457d8c4b117605c40e6824f008a27ac31f8ab3112e2bcc0d088c9015a047205cc86d10e2218c03e810310d60ed4014801110d209b403f800d017224f400b80f517a2176c5de80330e722e0c3f485d70fda29cc63f808b17f22dbc52e895715ce21445558c5d0782020c5798a4f0fd622844ee84eb019231fc0cf80be8193095c06b80bf8372312c0b881168173009c1f18256811721b452e8957005221a400b887110d603d400f80c90022082c5398045074a2f442ed8bbd00fa00cc39c8b830fd2175c3f68103076a2b5449e8a0518fe0cec0068b6f00fe2b9c42881711556317431f8ab315e6293c3f588a1157e2b1c52188c9178a) (ReplayFast.packedGroup 6 0x86435886910ca09b4010800300ea004c4388b8316de2b9c4ea826914e602ac2228af3149e21b43a2885f10ca21ac39c866b10d224dc01a88bf025601bc0228ad7177a1b3c48d807111aa02ec5b388fe80432184012804b079202840194003802621ac39c807510e22e0c57389d504d229cc05584330fd22f442ed8b6f088a2bcc527808310da1d1442f866b10ca21a46258021096a12bc45280bb18ba1b3c36f86e1177a144c3f5806f09aa025c0608c6f18e21e9c3d48449000600dc4ea8a7301562afc5218aab110900de45f8ad717b2271c5fc83c500ea0ea456a86fb0de6245c08080430d090086625886b0e7201d44388b8315ce27541348a73015610cc3f48bd10bb62dbc2228af3149e020c4368745157e21a401083e1040207fc5558bbd0a8622143f5806f09aa025c0298075002621b44388b8310d61ce45b785db17a22194573886918de31c422587a70892000c52188bf15ae00dc5ec8861084601344e34053818231741ef80648043312c009886b0e7221c45c18ae713aa09a453980ab08661fa45e885db16de11145798a4f010621b4434886504da217c0108c5d009624dc01a88bf025601bc26a80c1012e31bc5318036809b03445fc404b90c2108c1e480a114722644566403798de01d463887a90f4e040c42f87390cd6176c5e8869911aa2ef456b8bd9138e2fe41d48ad5067603ac20d805f065a01342d483391776014a019ca39056a12ca010c26d11ce05cc10a872b013e21440198020806b27540558abf009627ac1e480a114720ad402d84b3006e00b401a405b8792028451c82b5055e01544ea80ab04da2b044c889cd0242029c12782cb01ca017413e89a714ba0cfc4be8bb906a22672029c0cf0c89004e5b7886515ce01d44ea826910be218c52f81ef04ea1114579801317f221c43a280a9177a014c4ee806f011a0394539827c80a72b9c4ea826914be09d42198b6f088a2bcc1f785db17a2217c432886b002601d4438874501522ef45af873917f2218c0f788690e76014c1a080bb096a016c19e80a1005a02dc0dc405b8c3e03945c18ad910da025c625405395ce27541348a5f04ea10cc5b7844515e60fbc2ed8bd110be2194435801300ea21c43a280a9177a2d7c5fc873b0e7221a4431818d03de09b4539827d01ca2e0c45f8ad717b2271c436808518ba05cc257867111ce016c09d401395ce27541348a5f04ea1114579886316de21a44328abf00ea2b5405f8aab110a21ac39c8b83149e004c03f8bbd0fd601bc0228ad7117e014c1f3401390d601d4434886504da218c43883bf0062217c19d80bf15aa0ea400980a101a2015409083c50b2a21b423c880d13ee010c04d86f30179004e57389d504d2297c13a843316de111457983ef10d61ce45e885db00ea21a443288631706293c041885f155602fc56a83a903de2afc43089eb00ae24dc03488bf025601bc275801300fe2ef456b8bd902261e7c583850b017221b203fc8710752063442f85450e2214d442e8a69008620344364013810a21b403f8012812f021407e8c5d023216d404b408998ba02242da80108103020404188bf066a0cdc1138a428027004c62e40bd817612d405e8178815321c448d89a2810b2c34400808506f6037c4db80a88183294c0838096817f1d1443840bd913e12ca04bc085012e030a05cc16b161e0e8c50240b78966264205ac08918e501a6268807d01ca01a4573800114e102ce10684f916f20f0a055c26901562192058cc7901c102a663c80a8814b31e4376409998ee038204bcc770151022e6298c6281133144403408796f20ffa042cc7f01d9020e58087ec8103102c3f640498092218a03cc79b10d500ce019886a80e31f94038405980f2217a019c86509120cb402680590066252a03fc2df16d1004e35c826d002501e627f8876802701e4009407d81022192007c0cd001d01ee5c180ac80f312cc5cb407790be2c3c5028b150542163c160407590ca21b404b886a807f217c33585090e2a00fa029c86514e6014a003c225000d0096012886080e711b41e8848080830104434406f97a2176c4504065918e239c259405793aa217c43089eb126e0b5a00aca7310ca217c43089370029014e0f7844280a32f440a2402b93fe26ec590810b0055013e42f80730136141c024c85f0136010c3db82fb0a8207ac38c8510808f21a44e6827304a901165e885db080d01060008864807f217c29e855e8077010c04d40398f462e6200ac9d513d60054243403390d60adc168831e80630634169805301aa1e1a014c7e701fe12da013c2af03ed008e43082730196008a012c0cd00a100761e080f0802f0cb401e807a802b275409f885e80271ae409d401198ee005a006c33b09920222004cc5302110016436887110d600143a28096800b007443880090d9e20b4435802910d209b4006825f031a246c29a83e10ed6249c25a80bd01822834480833110c20edc01f800500262cbc107816d0021004e23c84ef1502213c15185431026054c0e74011856a1a2a004c86b10e200243a28096801321ac014886900120034096826d04be0634438807f0132004412c80c500260d0408d8025117612b425383b1077203a457f4013802221ac006812d001200a443486ab04da005405d816d096a2cba008c00910d60034096802910d20264355826d031a))) (q (q (ReplayFast.packedGroup 5 0x2fe45c18bbd015a01bc4ee85db00022b9c435848505aa244c39c8bd116de22fc56b8bd9138e21b4010850b160e0144011402190be000c16a80208047008c62540278152217a004c9d504d227ac42f8861126e01f41d28aab0c7e10f455f888514be015c1f684df07ae219c431886503de01a45c184e3003e00045738041000621ac24282d512261ce403a8029177a02b4037800910ce2194431886b00060b54020800b0062034c5ae886c80132fe44ee84eb004e21fc43682fb162a29cc059807915ae014401c8008804f00a45de886b0006176c0008ae7090a0b54489885f0082066c39c8b8317a22dbc45f8ad717b2271c436817f18ba2c340138051160e142c010cb0f01722c5413583b7004100a6435887100ea1d1442f80410152002c014886c804703f40448018801304340048099004e0dec62e80df00e6027462480b4802f000c430886504e60694104848503ba015401183c9002e2cc423882c700c6031c29782ac806b21a400088648067217c3888058804b209c030401981162004058802506f5003e432826d02c2000c5a1852f090a0644050820907ca2cc400783c903721d941bb82130031009e4008026805718840334029800613240c882dd01aa034c5448a28804f022c05884cf004b037c0528c4b021d00862c7803a8007000c433401f97a2176c43587390105000e00180f500e90076555801c8007000c000886480330ad4157808f058d005e13780248007000c07a8074802713bc0b380a30439000e434807510be000c355871510e21d140dd8873002600a405d86ff13520ea456a833b003218b452d401390e201d43a2885f00061c542ed8bd110d221941368abf15ce2754134886314be07bc0c68275088a10cc579886d10d61ce4013885f10ca21ac431886d15ce27541348a5f04ea1114579843310d206340f7800310e206ec03a87450e2a176c5e8826d14e6058413e80e50516004c25a84af114a02ec62e86cf177a2d7c01583a915aa007c1df8031002e07e44a082cb056a024404984b3004100ae5fc891d00f61c8c037804f13ba1cec0608c4a804f21844f6842302ae0f2402a80d1030e3174238802717f202a40358bbd14e60584015809500d2111c024828b010e2d7c3f58c4b00de272c4ee80c08043087c163401390be1c5435580fb10c611e402f8021123a166c486874102aa036401e8ba1002500861d48ad5002e03aa009c26700da039c2ca877e80072b9c03a89d504d22dbc009886b0e7221c43a28b8310da29cc055844515e6293c0018021096a02ec36786df0dc22ef428987eb00de27740228bf915ae0ea456a86fb117e0594587828f1485) (ReplayFast.packedGroup 4 0x188406d4013800621b4235885f10ce010400f84c1098a002c5fc8861001221942ed8b8310d61ce44ea89eb126e01f413483a515560004573838f0fd218fc579848505aa244c3358abf110a2f445b78077149e020452188bf025601bc4ee84eb002a0a9c001846b10be21c4020826d0cd621ac16a80750d9e00cc4168545046e2cdc01789d30406188c1a68517096a017c0094015977a2b5c5ec89c70046014458380150a15007e005885f10e2219c004886100ea1d14012801f0e2a26a401f8665123a1aac28987230ae6186c1f4802a803f2e0c435873913aa27ac42f8861126e01f413483a51556219c432800115ce0e3c3f48bd10012176c001848500ea21c416a8041034a1d14005886d01522ef45af817f18ba11ac5fc863f15e6244c3358abf110a2dbc03b8a4f14861fac45f806f15ae27745ec84eb138e2c3400c8051160e0054285400b90ca21ac43380030082069424282d50992002c06a80d3145221b2004c86110ce217c43880410006218c432800909922fe45558abf14be015c4ea89eb126e01f44428269074a18fc1f6843d09be0f5c0f78069170621ac24282d5122601d43a2800115ce138c00f8027177a02b403789dd09d600842ed8bd10e7221fc58a850b15c62b5c5ec89c710da008c539807900a1008600180410992)) (q (ReplayFast.packedGroup 3 0x290c271808310da312c4e5800b177a02b403789dd14a629cc00b8b3d04fa27340908595134a2dbc45f8ad717b2271c00c88b700a2004458382fb0a1618245754007800621ac4328485001200d40d9800104ee0f2416a8283056a2d642e78055122602bc01684b3000e13041308932800f09dc116801b065207b40f0825d000d003e431886710d600241e4800305aa219414182b5006a00b425984850366000402a800f167a1304023400b80060024019885f10e220b4367800d00ea2cdc311851b0151002642f886110e2219c03a80090016004c38a8387135200fc33285930b221d1448e86ab0a261c8c2b9861b07d2) (ReplayFast.packedGroup 2 0x10ce00040028864800301d443380f5001e217c432886b000600241e482d50b9e2c3c050827713aa09a400e8abf141e317414182b500aa121448985db0e722e0c5e8807510ce2aac01a80010cd60f040068ae704622fe457984df07ae001c52e8275110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800400000404000040000000004000000a020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800400000404000040000000004000000a020000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800400000404000040000000004000000a020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 85, 87, 114, 154, 174, 182, 206, 219, 228, 235, 250] 0x40008100800400000404000040000000004000000a020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
