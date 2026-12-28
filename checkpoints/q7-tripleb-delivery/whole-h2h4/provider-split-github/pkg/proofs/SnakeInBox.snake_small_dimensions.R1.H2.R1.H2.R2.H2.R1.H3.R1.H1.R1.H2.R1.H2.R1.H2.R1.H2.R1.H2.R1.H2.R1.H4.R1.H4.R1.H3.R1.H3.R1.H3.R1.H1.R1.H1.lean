import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb4561234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66891)) (.fork (leaf 0x10616d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc4d82302)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121812)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc54839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc8589310)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x13623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x122894)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x109145) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc6d8623e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118629450))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xce595242)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba56d236)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x101147) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x104177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc51833) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10915f) (leaf 0xc357f23c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x102159) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd1d9c336)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5563234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11f88e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239434865)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcd593242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10115f) (leaf 0x11e88c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19623445883) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd159b244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b454831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758730c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17e2dc53837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xcf597242)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19626c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd2d9e33a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x103145) (leaf 0x12222408809)) (.fork (leaf 0x1722d459895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11f80e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c428831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121892)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x120810)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11e80c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb0d5a2b2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd0d9a244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc758723e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6a054)) (.fork (leaf 0x1762d459833) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xced96242)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x85)) (.fork (leaf 0x10e1b1) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233448851)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x104147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2844e895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc29833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16626c49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x107145) (leaf 0x15222414809)) (.fork (leaf 0x16a2cc52895) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc658523e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629451883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc598a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xcdd94242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa25449815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x101177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd1d9c244)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a835) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc7d8830e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x122814)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x87)) (.fork (leaf 0x16e2d4598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x109147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcbd9031e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10316d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc4581300)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11a804)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x123816)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0619d833705d90cfe1a0833f05d912867ae8f6c87b70f6c6cb449f87b6365224ec3db1b2511ee1ed8d9088f30f6c6c743498692329a23ac349194911ce1a48ca288db0d2465044698692327a1b9c3731931118e1b98c9688c30dcc64a445f86e6324a22ec37319210df61be8c7a88b70df463c445386fa31da21fc37d18e910e61be8c728857002c635441b8722306220cc391182d105e1c88c14882b0e44609440f86d62fda1bbc37717cd10161bb8be486f30de45ec43b586f22f5a1a8cbc9076a0d445dd4403876a2eda16bca9d05ad0af654c82bc85772a6415d41159532045204cca9d0131022e54c808a87fb1ebc4b243fb8c2a185c55c43eb8f2a25dc4a3407980f20bb21eecdab0f6236b21edcd8b000236321e2c6ff0e021c0c38282f310a6215c55c43c383222a8a1e0c9dd1546016455443bf95421a0c5978680877b2fbc5f880898ac20224555437d98de0c146384373991a323c094caa302521944552437198fa2bac63f4353995232ac1a5c15715450d2664d830b19390c5662e8c5b15c630ca06ec0dd188d002e0058c57188e0c5c00583850722315c18a8c09183230ac005839106d6315c18a8c59187e31046198c27182e0ef46034317983a2b8460f4315988e2ffc56b8c0080170efc1a4839118360e14606837d17fa0ddc5f68373062e0d2c1a98371062a002c7b58f6916f9002e0058b8a862b0c545cc437186e22e8a1a9c35317610d2e1a58bc0862f0c5c5e8437386e62f7a1a4c391070a0dac1bb8379185e30c460f8c191812302c6008bf917ce2f641e0835106922ee45dd8bb5175204dc5d343c1979217bc5e243bf87220e141b58c43188a30cc1db8c2b1832302c1decbf717de2b4c5f843b79866307456d8c1e876b0ed45d282f7174d0ed61a48ba88723303c1848c10870b0dac1be8bfa86d70e141c8836b06a20d245e58bcd178a2ee45dd8bb5175204d45d3439186f22f6a1c2c37717d10df61be837906e62f721bec37717d50de65e9800317a90dde5f0830317c50dce18b836b179d0c5e1a58317177d0d2e1a9834b175d0d4e1b8835317410dc61b883731ed23d9c5bd437380162e221b8c315172d0dae18b835117790c5e1a5831717590d2e1a9834b173d0d4e1a9836b1ece3d945bc436b80162e1a1a9c31517290d4618b834917550c5e1a5831717390d2e1a583511eca3d8c5bb435180162e121a5c31517250d2618b8b9b06920d2c7b08f5f16e50d2e0058b8086930c545c74317862e0d247b18f6116e90d260058b82862f2e4418aca9d1719002e54c8b7e80130024596800a86270024595800a86230024594800a861f0024593800a861b002458f800a800f0024587800a800b00145648006861700145638006861300145628006800700145618006800300045608002860b000455f80028607000455e800285ef000455d800285e72a7c54d8ab485e32a7454c8ab285df2a6c54f8ab085db2a6454e8aae85d72a4400542e9951a002a173ca8b00150b96544800a85c727bc00542e193da002a16ec9eb00150b464f4800a859f279c00542cd9252002a163c7c5000d0ad63e1800685631f0400342af8f7e001a155c7bd000d0aa63dd8006854f1ee400342a58f6e001a151c7b5000d0a863d98006853f1e14001429b8f06000a14cc78100050a5e3bf800284ff1df4001426d8ef6000a133c777001509763ba800a84b31dcc00542498cca001a123c663000d090633080068477197c00342398cba001a11bc65b000d08c632c8006845b195c00342118caa001a104c653000d081e3178002840b18b400142018c56000a0fdc629000507de312800283d7161c00341e98b0a001a0f1c583000d07862c0800683bf15fc00341dd8afa001a0e6c579000d072e2bb8006836b15d400341b38a8a000a0d8c5430005063e2a08002831314f400341878a76001a0c2c539000d05f629b800682e314d4003416f8a66001a0b6c531000d05ae297800682d314b400341678a56001a0afc4f9000504ee27b8002827313d4001413789e2000a09ac4ef000504ce00384ed000904c600384eb000904be00384e9000904b600384e7000904ae00384e50009047e00384e30009043e00184e10001043600184df0001040600184dd000103fe00184db000103f600184d9000103ee00184d7000103e6267800881ef130c00440f589820022079c45f001103ae179800481c70bbc00240e185da001206fc2eb0009034e173800481930b9400240c585c6001205ac2a9000102be1538000815b0a9400040ab85460002054c1390009029e09b8004814b04cc00240a382620012050c12f0009027e0968004812f04ac00240838202000203cc0ff000101de07e800080eb03ec000407381f20002038c0af000901be055800480db02a4002406b814e0012034c0a50009019e050800480cb027c002406380f20002030c0770001017e03a800080bb01cc000404f80e20012025c06d000901260358004806f01a4002403580ce0012019c063000900c601b8000805f00d4000402d80660002015c031000100a60178000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d005e002801f000d0056002801d000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a463e6868f937e26ba345c843154d1a264a38b5d129119fe44e8aaa8437086c552448389062ab2332c67f1541126e24d8aac8cc717fc30e86618c160bca0ddc1b903760bb232fcaa10216067c0bf465d837601ea317c7df0fc60bba313c3e507c60bb2218c431086e2ada311caa9124a0c8a310c85110b60bca30fcaab11462d74452461d8bfe072c2fd45f984a2096c58687408bdf227c55545c1843e08622dfc213042e02842bcc22105e115163108623157114be4bc897512e625dc179861d0c3e2ae228ecedf12f63b82166caab05e6153c07488a484cf099c1668ab889db26fc3ea89ac863b07bc56881f2851b154c2eb41278d261a3c55c403f813e0bc201ec7d305dd00ee3878709157100a647288df05e5009e5778196804b25f44bf8ab8804700940148027007600fc553803d1542008c0938aad0a8a14ac4e3851d0096012400182f715460c7427986270bde0a342768539048215e42a18aa50c5e14ec3c78aa6863b2a8c0128029004e00ec01f8aa7007a2a840118127155a151429589c70a3a012c024800305ee0c7455180250052009c01d803f154e00f45508023024e2ab42a2852b138e1474024800305ee24842f78539048214bc4f284d9032e2bbc2df452f954e2a8455689c70a5615142f785390a3a09044908aa30b7e2a9c5508aad138e14ac2a285ef0a7214742b085c1046e04bc49085430cd20bbc0c7852e863b2aa4190831d08b21ec432e8aa30bf22ab232ec5bd154a2a9c28e865d1692193c32f8aa70a3a13f414b896f0b020bcc0da88c28cbf0bbc2a6855305e62aac2f987d710060aa4400465d954a29644b2462f85de06c40c786fa8bdf2a9c28e862f0bde17cc2ad8aaa8cb71f544004659863a2aa232bcce519f5195669882251a65194e2b286f68c532cd430241d991922cf44614127804a009c01d803d005200fc00182f7024e18a45538aa1155a271c29582410a722a94551857b0ae229640ec45338a662a92328c8a7155518fe0d881fb05dd18ce1e784f68b0b0f242c245c193ba17020eccaa50de61bd414681d9049d16fe55285710b7e296426c876f0de518a65508aad0a562a9c2808545154e2a844e38925154a15c427e8aa51542296426e88c103660a8414d82ef05e6193c314866b0dea07ec33e462f954e1f2c2c888030bb218242684297954e0a5c14f88008c5b232459f88c68c571eb4177462983c6077c2ea46279546066c57884d68c4b25a45b0896c84830904550452d840214b230bc63b0c6117d642685f48c2b06d40ee86008bef3c541878f168a6318ec1774127807a2a84553803b009200fc00180270052008c0128aa30c2a185c5518aa1154e000c55689c70a0214c40938281033514c65518281155a2a840cd853109b204a42be81dd0bed185e5548aad138e14042fc4615804a009c01d803d15422a9c01f80290a8a2ab22fcc54315462a842be81dd05022a8c0cd84d70252049c22c857b0b6a0bca2a1c2810a6114be29d8aa1154e17dc29c84fd05e6150c3c4852e8bef15ec2da82f28beb183c495452b8e9a14aa2f9c38d16360e222f8ce251c7516ee74d830d1d3916ce79b85b289db2a9c55089c70a3a1f34401883b0e9a15ec27682f3155607742dd859d0bb117be29d8aa705e613443c9880315561f2c2dd45e9963a12122e8c6fb1549171e1e7847e8b831eac4b545bb86720e22276caa10e9a14ec55384ed0f26156c2a985ba8b7f29643d789671182158427e45bd8ac214e44b545bb85de0bcc33482368b6f2aa4228831c8b6b0a842c0896a86230c447a045b386223cfa2d2c97512e62ae22c3c7d7100114fe1e4853e8b0b12542434583890e2c1423e4581954e0abc15a87fe8aff094c581824e8afb1d342c785d885432a9c15082a30ffd15ee550874d0cde08de550867f046e19f22b0c561154115e6550866b0c6619f227ec1e109f9090612082390cf515de2da85bd0c0113f627e82f28a7314e455045758b16152a2b0c247047619ea2a4c64105e5151e5548451063d151628085350a56149a27ecaa709fa0ac43ff45438a9a06cc17987a3118d150624c84828a7f2ab425784f689fb078427e453d9546114426b453b954e20045b287fe86233cec1888f3c8a730824108867a8a6f17ec5a085fc8a6b1d342c785d6813b19bc4d8401980320272299c1fb03ee1bea298c1cf049d140647f85008a5f0bbc334852d83ee19f20cdc19b154514ae3af852983860942276c4ed154d149e2eb8b410ba90b5e3d882d68a3b244447f838c8a0b07a417944f7955a06f427b4501921224445558339071513f615582f289f707a416382f289f32aa44178b65105913a63a684e88983130455544f7892e121227ac29f05dd13ce554832116260c72190c321155113c61d58aa889df2a843a6866f09cd12062408aac89db1f24275c78d100113a647f859d0bad139e5508513138e19f2272caa3024e11341e142a5917e0a9446244e38c9e0bba270c3050c7219ac31844df8f5a22fa26ec8c716c6231226dc8d11486230226cc9e509af065455144d390622d8441a44d1908220ec17944cf95521f944ee882c89970f64262c4af08f912c62588a5f154903a646780e889870d0c1a282ec898312cc45180e991a60bca073c0e701d20bc225fca3d090912f642f886305dd12de4198aa889672aac44f82ab1145) (ReplayFast.packedGroup 6 0x1b666b0840488f31ef423c86d91abe1ba46b946d98db236023decd490df734d4370cd1f0d9b342435fccf90d7b338c234cccf08bb0d4c65d443998c20ef21a9c6ad06a611a422e8c8118be10e21a9c35319591ab662486a9984230d21dacbb5076912865d983b48837128420d86bf1ea5106e20d8f5a8943128435486bf1ea11aa620d8f588bef17dc78986cd1e1117de2fb8f1c893f127c78886cd1e0d127e2fb8f1a893b12743678e98893b16ec753447b88f61b3c74b447b8b763a92239c47308f60f746db447b8daa3712239c6d11ba511b6236847307ba36d2239c6d51b8511b63688dd088c3118423683dd1b6511b636a8dc088c31b446e7445f88be11841ee8db088c31b546df445f8da237321edc3db08be1ba46bd445f8db2362221fc49f087e1ba46bc443f8db2361a20ac49d082a1ba46bb44158db23612202c47b080a1ba46ba44058db2360a201c40308e602ec642846088070d4c65843bd877a11b422f843f19050ef61a98cae876b105435e83bd080a0ed420186e08d371bfc55487030e0a1c0435487a505e6147c418869b0d5913c63eb87dd0f9a13c41c445bf8b7e2a9232ec303012a1972081c30502a20484081461784c604440f9454f873a1bea2a5c3030a9e152a2abc3030aae152a03dc30300fe01ea2e0c92511ce0e3a059c3030166025403d4545860a185a08ecaa5023a1702297c97312ea151429747bb860a053c0918102851b16541464575860615d2265c4cb1559011e0238aa68f73176459c85de8f6f094457d8254890b1214556452d8a5a2a82058c30901611de62428aac88fb11f45564487890e2ab237cc6f915491bd637a8aa48def1bdc55246f38de62a92003c0070ef11a163428aa086bb0d74555478780021e1a187c30f13e11ed600287c6899b20b45544313862613322c4c3090b111ece4528aaa8f57228455540998ae60262156c00105591e864518aaa8f3f2024553478b900e2a9a269c4d315511e1641b8aa88f0720c45544781860a040a1afc35f15550d861b08aaa86cb0d94555436386c62aaa333c30b0ccd1dfe181807a80730bdc01c4197832e2a8a232c30f08c9064e0c98aa283030604550417b82f62a820bbc177154105fe0bf8aa08c630c143184215842a2a9210bc21715490a76003829c84330864552431b86362aa2340c681154119ee33d8aa08d071a0c550471f8ffe2a9a33ec67d154114664008aa689ab0c4c547447f900a2a9a191c32315510c6618c8aa88013002454a445388fe2ab220bc3030a950de600484d4862f274424d8942808b01145538519154102ee22980bb18ca316c3088c5c81771c7c20b8c47062e105c623871f01760de461c8c21082a1af41de8405076a1b842018bb315962ed218bcc33186e0c5c1bc40bb983a02ec60f477d836e0a0e141825a8ef7394c0148e5482f305e455047778196031c17647758e92157c2ed4773874223e41c647718d2a03a23b7caa302a204841e1457d8a2615f2045c08901150f4e1e982ec8ec3002426a475393622d9c4d546e18dc22f1a20bc417189d1b063608f308e5b1b04797471f882e31421dec3bd17e51af635e8c028e332aac3cc890b113d1c5e4018aa6832b033c0e081948e0f07c457681f48df72aac1d08aa70f32229a378cf0b13be3c320cac30306760652377cd310e0e34ca376ce5311aa3952375c517100d1ba66b882871add1b9e69f8d411a6234cc6928b0b1a391b9670088431c051b8e3788aa48ce30e2456c83928cd7033412d419983322a8a323c8d1119a2ae22f1c865098b131455645af872e0e941c9458388a2050c21644ff8fb6142c400442b8cd619c41774287850e1dbc55241d783ae075417643ad87560eb420cc5710bf5103e2c18aac876f0534128439182260c721c2caa702de061c3ff436f86de2354555431f863e2aa21bec6730cea0bba1b9c2f709fd044e089864715410dc655387cd137e20221b5caa50c9a1c0437a434990d6219c17740dd9c020cd4701400b86e21b8c1a4837306ee322c1be8419081e002c1b58385072231ac62d8c6d183a0edc06e8c1f18ba16bc5f840dd97ee302c06e8c1f18ba178c60040dd9832301c60b8c2d187e0374629440f881e309c2158315187510662158315083230fc62a800b18d91b8e1a98cb486e3332466386e3196e0dc465c46e386ee321c231847508b70d4c659437788b61b8c20b8c5506ee106462046e398d2105c6278c4718ce31745728c5a882f0ddc61e8c3b076e0de61a88c2286ef0d442078c2886a3105c37186e506ee0de437083508dcb0ef45fa46e38d7a3012370c6e1178614945e246e195522a8c5e2805b17851b666be80071afd1b566dc80051b751b466e38aa70da2371c17e8dc88da32aa43e88dc88d9f3a344928e8e8d9b2a9c78189d31e011b06796849b1e551afe7a683131e9d106e7aa80091ead10662078c2d08361af41c28c08881f106435f83bd081d1afe35e8c068427084c55246bd97fe15cc60046bb9bf6383c7088e011c0637d458c8dea808f145c54c8046832b020403d4191954e1f6447f85091001027e5518191013e065235bc90712022ae235ac49b090d1abe381870109a11ab64258ab88d532aa441688370a3e1a6c179884715711a6e422869a8d4726c45b489ac8d3721241794699938226ba34bc5e70bb51a4e2c5858d05dd))) (q (ReplayFast.packedGroup 6 0x4dc09a85fa942718040b485fa858f0a9c1634a11954e0bcc4248795056a1e7a507c60b0a1e232c506cb370bb1282e306860f157126e6553884f13721e7a504cb390ca1281e179851f0cc5281630485650c01280e226842c8aeb15ac2ba45278eae144c2934a0182aa27fe144857e93fb275416e896e93f72a8428989c7085608da3adc2b305590b4e38b82a90a31094e3ad875704a604fc55042ad85a60ab24fcc2b10546230a4fbc9bf154d24464888aa693eb15c429b49f3854e25924a7caa709a2253c17949f1954e134417987950f3d26364c6879e93df15c437e409386560bc203ec09300f927b62178ab692e30a044b849eb810e27124f4ced31dcd279e66f81af19c11abe69887111a65194e666845e877b2a9426886af0ca50d462b586e2862b0d4418a83bc93cb377c6fa49e399be1a3467049e199be069c670493192622aa24efc0e903b213743d3856705e52766469856711891e7638a82f2857f2aac3ce8a99057d27266838d0e938b04440f649bb9a621c54699422d8dee08b437149a38ca207842f7499585f60bd417641c1837e0704176478395521e0c5af84b69327147c3c1498f9b321e6c6cd49878f32253237fc6ff130d2636599878a9317190c4bc894093132a943808876930f1c1455c49839c96398203ec07d0efd25fe144897182aa093a4b3c05710690b5616a82ac92bb2aa426882f30f461e124a8c39d0715253e3ca847e927f18f417741718cfa05c4341493d885626b249dcec312733b5c7754937875619c2498c7af13ba1e121b7c36f05e124be3df86cf06221cb422d85b308e924b60b681870bf924ae38182f292530bec17a81d6924f0e3c58a838a920f343c69249018e2e2d6423f45058aaa105a163c2c7118d0a962b888c5054a14143004371954e1344179879506e123ae2ae88a891d31c0c2b486f691cf000417748e3954e143c38b8891030e2cdc2ee48e18aa2105a46fc0c3073a0e3a46ec9430476252a12ac24f15ee095246dc5110e2e062433248d9849208c437c48d58c0a2cf42ff48cd954e26fc3cc817d8a3205f43cf48cb8a1e182c2ee48b781d20bcc3c987b2916b26fc43e48af8c12159c30048ab955a070c453c49908a5229621a858291472aac3cc8a3b0bdd2286553851313a2146244fc56d082d1116222842c913b2424289855f0eae175a449c12912c922460c3817d0bb121fe30485590bb521f61e88848907f20fc552487b955628ec38c4879817a03041764215842a2bbc10b48778c9a1be2439c9e1001109a60e7826890df26e44d940f1954205ec574818081df03c40778ab690db2ab424d81bd090521ae284837290d318742ff818707a1219e140825a8cd319b433482ee90c3142c1b941bb85da06ec42b485b820a048c3c04857820a04f43c04855839a078c30045458cd21512429c55b0c12176a428c5a711f6156c304874d0bb5212e17984d10f4a1e12424c94b12921e5432182f2855f25241578942908f1e3c3c348458e8e19bc3a0483f8aca1c0c41bc5d116921bda134c0c304d10f4e17681bb02050f464bb897905e5009e551802709ad0a461e883d284fb09f41488ab6906b01040608141007116162c28aac90671d040e788318ece2a92417c1210f0120b61f083df05d920ae0bb8af502f120a60cf81a305e12096043835c84d30a04134813f04b51f0e2cf841687470e8c4858aaa8f7b0bfc18082ec8df7021c55546e990a22a9a370ce2f1c911b667178e428dab381c70e46d19bb637c2366cddb1bed1b0636c86d08d7f34dc6a546bd9a6e3542356c45d1a411aa66858d208beb342c69343bb877633ea1a9c35319ad132665e8cd688f30d4c668445f997a3342202c3dd0dd238221eec3dd0daa37ca1eec3dd080a117c23c8da087bb0f746ee4405898e10143de8d62898f12ec37d8d4c897711a43708d3888d311743668d2288bb117435f8d0c88bb0eec35e8cfc87770ecc2348ce687670d4c22e8cd286a710e41a98cbe861b241418685f4852b24941d9411b852a046a1dcc3bb07710b7e1dd82de85930eec16442c589760b12048c4bb012112e626484b885b7132416d42c1898e0b0208bc4c7022d0236263808c86a30d443e143bd86a2312c1de86ad18c510e61a884390d5231322fbc5f70d811efe3df86c090473b7477848219dba3bba40ecedb1ddd206e75a8ec890333ad476348179cf21272408ce511ccd20367278e669013394473248079c9e3992402ce251c79200e7138e3a900337f470947ff9bfe384a3f6cdff1c291f962398de687b7355c1ed47e39ab20f6a3efcd2f1a851f766968d428f9734bc6a247c99a06345a3e3cd051a31002e0058cf28f8b002c67847c3989610e21a8c7c306a230923e1cc211871106e7a2841a88eb3d0c20d44639e8a3d2222dcf431e9102ee05d8cda880702ec66c400b8176002c66e43778806330205dc7c308b611d423180bb06ee32223e1c40319891f062018cc288373d1c20d43119e720c42360cf270d811cb6791872c8bef3bfc2fb47bf9dfa17da24fcefb093d1b3e77c849e893b3a2c24e447b9d1211ea2ddce870b761b3c74a45bb8b763a8a374cdef0dab0f746ec44739b4e11ca236cda508d911866d184608da3367c22f43dd88f21b4436a8d9d07ba36ba36ac6d51b791b463688dca87b735ac1ed443f9ace10fa20acd650829) (q (ReplayFast.packedGroup 6 0x105a59bc8bf16d62302599c8f105fa0e2a596c2f10af202140348ac700ce02c24d5c9b3169626aa595c15504b52ca665c84c9154233a467589e11996117a593c3ab132a17ca52aca5500112c960db8866963f1d9c2c78600963b0a1c14086f69637163c3a04b11954214345884b1987820f0a58bc08703d92c4e3cb87aa919303a417987a711912c460b586848a47148c2908318961f0994061825095cb07745724b0b8ab618242ee4add924227d2500c0cd14012b56698822f1a650d8e555836315aa0d923efc25115ba095a3e5c7df0f9634c46998d291a3a2c2c68d41dd8bb207742eb4b0184ca2ba60e1825a94df126c549498f82121eea40dce011c0621645534819830e05b4301449d893a206a230c49d1031105620a8460817702ec677481b94de206a2ddca6f1d8911ce2dd8e591ce511b6236898f08e637a254cc46d1bc929de2368de28b7716ec53b447b9cee11ea3afc0cf15d1116622c8aa284ef09dc3af8aa09097212c55446ab8d5619bc3a388328eb70994061815510cd0cde17a83370eb529964848b00904b2aac252882484a71d2412945558d4e15543e1485b827a216a27fc4ff154d1bae3758aa689c3043c27045a190ea168250aca65154502fe05f8a1486a30d44552490192022a9a516c49b09050aee3cd82ba85731e6c54c82b8856f1e6c54c82b68993128426447e9945a2a923f3c7e90fce0bba586c9c705a52c1e3cc89bf0a312c16066892696072ab431384529603157c57e4aff8a1e1e2a57ec799147622a257dc799154d2bde73a847a95e718bc5544aef90c615b426e4aed82ce1772575caa7138e144c28c4ae981a20bb2572c2d305e52b8e06180da95c318f43184adb92ee1e9c4b444d59472135256cc3d507ae0bb256bc3ab0729138608080fd0d3e1382569c5150a312b063cc88a08d831b0440c432f865e2b0455b4acd87660eec32b89e119950dd61ba86ed1555016e02d8aa280cf019403381f0857b1e6c15e4acb9cba2b2653b8e710b75085610a8aa4958f01b403881f080d301a403781f0835b06b414e477199be33844f18770958b1acc35882ee952f15cc2b88a9686eb394c1ba8e54958728d426a4ac19c020ccc70147878f221e1a197ce031c020cbc55fcaa90dca2a9a345ce011632380a199c68b06662aa255ecab7088e069426b4abb9c061fbc55347d98fce0df201ec7d900792ad647d88f4899f2aa43d784ce95671a842b788e087fb27741fe4a8d8b2e15443508a8c8fa3051c0a582ec85fb0bf455487d1154d2ac655085130ebe19f2557c0e305e12a7e0f6806b03e52a765528d1b0dde2a6e6928d3a94932a842898a48927729bc49d46bb8d7629122bcc21f0af12a5e05882211549122619c849909112a56320894294bf030c52f4a93955a12bc0de848495232a94509822d05492a3e438887505dd2a3643a856f082d27b621989ec8dcf35043738d1b1a492a2e1e8896c8d5f1abc4dd82f2939b29bc761474b8e96273426a489391261e022d6c55b05e516ae2d685ab05dd1e6e3cd8aa695131d9c3714a8780b216da541c7490abe175a540c945168a252a53fc10903d9211e3d687868df7041413981ec8cc31f4c42344e98a2613a2158c39d067a249a0bec79f02fa0ac417943a38746099406d89090df516862d0889e888b10bc22245c78c121982052c1ed014a07c2292caad092a171a02dc05b0a4a2aa2511c5930bb528261a089508cdb168c336852110c124be3c78316902f12641ae47c1920a243c55c47ab955628243d546f18de224ba360ca23102d16ee51185ba894312843e044bb931e1b02230c98f08c10ed625083b509763542236c98f08d91f964c787e486ef12841bb4353876a12841a940bb894202ea1eec4a1131e0ed41ee46ad89420ed4356446989420ed42344405876a12844c784051c3911e61da84a108f1131e25083b5098d29e61da84a10976352a1ddc4a1076a0eea1d9c4a1076a0eca21cc4a1076a10e218ac4a1076a0c5222ec4a1076a117469347c980161f223e3c00b0f8d1efe37887be8bef1bc42fb449f8de2127a367c6f10d9d206e754881a90333aa440c447b944611ea24eca231cf6127253bcea91d6129be7548eb294db16542cc82ee824b04943c0404982f201240bf415d829e054c176415b82b605741764a6b8caa34fa534c9b7137a2ae2533c2f307a21e944b5468595421a145a2866494cb064c57e819a94c734c41198d3294c315a44614a5f84ca1eda528cc5d0c22316a527cc1d0b26307a526c15514970a0412b4a498eae19f2523c3b5094233341dd4917922e23d2281c51b0a060dca4f5c4a513d529166f68e11148337d451fcdd51bbd28f67068dd50da12886188872d0b662882516c6f3169e1b8a1a8c7670d660d4249ec9c712790b4616882e112d91ae635886b91457030c13287b694531f344d74a2788a211643eb8a1f937e26ca3e2c7b10c45100e49289170be5002e25087c50806332c5128a1f0015100e201800a944b278465b44a198fa044c63f43b5954e0ed428b84a0931f263c5534a239cfe244473e4a219e96106a50fc377017522de45b8aaa85532a9c28584ff05521c5a50ec0c312a128560a58a1494370a8c15888c680a30144011803893e727cc4b64a19873a0e5250bc2b105462302270c2ef0c9e1382474c8e9154928560208038826f) (ReplayFast.packedGroup 6 0x199431d818915e52c4e55682f307a22c4c611896e8f0f26a43c3842a94bf10742108423084a280c45380631542116452f875b0bae14344e0861f01d20efe55089790c822d8c10883be94bf19bc52f893b154d30965508b110a1a05c41b986850c76061417785530bc1308e258849b0ef1303e5a48c0e984305bc2ed4c1f922223ec1c54c1d919a22d2031cc1d00c6307a59dc56f1675307e5c58aa3084a2dfc552466b851219aa60ecaa90846108420e85831545228e2af88a2981b145c5fdc9090f321462031cc0d155a0d0c0318421084a03440e1875f020a2ff40948bfb1545306e2288a4d18332aa45c58aa4982f154c2b687c2982b06dc52649b5937e1f344da4c13838e2ff2606cc0d154528f66f68de11bea28f2004c92300111f8642e87e0982316944b74c0f825a04c46004a07940a281a606c45115521084207840d155a116425887af124225bc59b897712f2159c179851f09f22a9a605c12b025e30022bac5530ae92efe3cb8bbe98132c4c5b24b35826204bc2e38605166a2812603cd31179634ca602cb3d0c09300e3f3891911e930061e8896f0c4a1e9432682f297ff26fc3cc88cb128621f4362887e97fb04143c04bfb884210742118425140611441e98aa9154a2fe652c83fc914f2ab419c88a697d70c24179489380021eb4449875e97cb2fac179427984be09e412b4bcf97ca0bba5e3c59b0a12175a5c5c7af12421cb62b88a59166d16ce39685b289172ab424584a90ef1200e2af889d122e05e219ec33d179e200a566cbcf1715293e5e38a4f1599291e5e38a4f148d1bc65e786f08dab0cf436a43b5949e2f1c1da4805867a20122f8c33d0be10d4e52783528d5b293c5e386ac88d3293c5e3846888f3293c23c44c7949e2f1c2634a79949e2f1c53c43bb949e2f1c1dd43b3949e0eca18aca4f0629195e5e3865688bb2f1c527845c8f932f1c3e4400b978e002c6818d1886232f3c18845b3979e16ca5fbc33d1c412fd65e38d0097e72f1c67f4bf1867a388a5f7c37d1369245e48485170bad228e48488a28fc31f8448b4beb95521e945f5884a97db26a44d2874097d72cd425b4be98ece171c314c6290c012f9e55489210a3e25725f2c64f12c92f8e52c87af12dd2c2655684871612114a5f0c58f0b8e178256fc38b15be0e4a5efc3ab019a0e22495c7011255041e083878097bb1ddc1c4491791f62a142ce891697b72a142ce8740880b163c49088af140d0f765e3833d149e0f7436a868b080928865e785f714412f6632a8d1a928b044c4a24bd79a7a341c354417b954e0cd402787170a1605ea5eac9c10cde26b25e9cbc7149e11e432b8a2507750fde35e841481d7126c1fb8799129502a607580a905e12f463b3869d10891a2e6f5868b1bd92f3e7998a5b1e690cf670b833d1c2e219470c433d95560cf470c47c7978e34043e346e79a561b9a543ca8715512f362ed8b310bbd061e5538385030e2d9c3c54bcb846608bc1784145828a2a8a417c107105d2f26555879317592f1e67a81c519ed29ae5528d1d1a5229aa5e2caad092a0ce42294525955a0ce42924bc39c021ba47014b21955a2c8423e4b9f954e24245cf4bc1939a3b5a5dfc97712952ef635f84ba9537341c32a8d0f15352eee24b81f29773053c0a984c2976f0eac05c838c95e72bcc3c14bb58212040a5d9caa908a20be418c4bb191fe24441c94439949e10e25bccd111a4a2de25d7ca771bf12eb655589090abe19fa5d5c39d01720e3a5d4c73b1a8d2e9e3ea87db05dd2e9604481ec974726fc4a54b219642120a5d0c6a50d4e0bba21cca5108712e7e284878a8f7720b43dd47f38fe21fcc2eb46318ce618c25b1c96b16c625b25cec1130222250a5cdc15102b2130a1ccc3a507320e325ccc6410d112e5e55683d915250ede13181c3076d2e5620a8d3b1a9d1f7e0e187de972701dc1094b57836e095a036c35d00da0d9220acb57082912ee5ab84ba887f2d5c21f47e396ae1f8a1edcb5707b50f765ab83dc880b2d5c2024b918b2223fc47a4b8f8c86171a5c6c9d3154d2e2e76585bb1dae208c378851d1dd52e263e68aa6970f0a0412740cb8196015401c4b8589620ff2248c48d092206825c1c49106252e065a582af04920bca5bfc26316492df65538b77086a0b4c5bdc513154124ee48485130bad200e6ef8dfb0d761fb471188031c6e201c72586c11cc2207457b893b0de11aee6fd86ba9393044413181c1010207b2467c58f0e921d023d1cd3f0dce1bbc4e4469599be1a54670462d8f46233c3164b798caa34ea44ac897112a250a5bbc9d3154d024e7008e0301ba024a5bac12d026222da5b9c7430e9e2ae25b2cb6515552dc628382ee96df001417948c981d223242b484dc96db07cc0f782770112175a5b4c28704ad2d962d684c096272aac4678b12843b088c10e8ab696c3055c2a14b5d9c0218847014b598c9e18c2597cb0b165e214a5abcd5d04ee356a05dc0bb199a335222cc45913ba2aa2435c59910d5254619c89508efb19143cc89428c33098c066814d0ef9184e309861905e52d56421832b15512d46550804504e60602019c03500660602418c28704b615fc0db8830969f15c4509433f955a0cfc4534b4b928a2d6c4a446338c662ab25a2caa302860f0a59fc59f0b460bba0d2caa900b20eac18c41a1834a068455b4b3b8aa6)))) (q (q (ReplayFast.packedGroup 6 0x24243768ef30ea63334634837d0bea107463d8aa51a3a355432a86a9087e1af4588846d082a12ec54c8de1147a37e435d8bf70fda2fc471c880510121c8c71f8e4a8e47398457b849d182e1c8c1468abb1baa1b4436a8e351916397456485bb1dae208c5104c8b9c7e391a630c7d50ea630ec1be465d81021972629c64f17f114162b78504989b1d9c2024ac3921a2b0a3cbcf210f2d2dfe09f8b7e827b050409e82ec94f329e425d4b119a0e2a844f08cb9027e19ac5884c3f9bf2383a61bc7510e8a16925bcc6c11cc23132510c51d1dd63c845104acd868a2b3256ac69d0e812b362618ad903a12ace69d83f69127322c5bc47979c9a398457b849d159a2b2472e87819c7e391a380c90314d115fe07483d10f2e0bca1dac3b5082903c60788aac849326fc3cc894281e32a840788aa3027e15fa078caa1154604fc078828116ad03c60788aac831b1e2c5b3871e83172a9452c864d16c6092437a40f1954a2a9c5508aa3027e351c22c8263185e32b40e18287199a063412880cf01a2164c3c08aa1027e098c0e182510b2603440678aa50ae232b40c5828714b2242422c87010abe1fa4559811101e22b64327864d02fe145c4498ba7192a2e3416947818f02164c48c8cb08f0337543768cb906ee02ec3e38bf5186610e45948bf31a2a1f2c1ed8aa51a3634a43d18d53087e11b45278bd71a9e105454c8aa113c2314c25d8de11bf61fb435d8bf1100a1b346488bf71c7220247348d0714a2311c0e1826308b232c44908aa91bda1b443c0808915aa38d47268e6115ee12744e28cba8f0339a46838a5103862a844848c33027e278465c88cb187e38d47268e6115ee127465d8111092e2b643c084c308a51a7e552864f0d3e1bd256acc370daa2b546304cbb9de63c846534c3f9a3630fc5524cb5892e32ce56c845296af098c5ab4cb18ae22964502860114260f445b1896f0c9a32be3d385c6995b098c0e18256988324646204cab8ace1622602c5c7180a198a4e2c497138932a672586c11cc2328e57b8ca69777098c55681cf092e2eec6518aad039e033c0688ad90ef207e42298257028e130a653cecb1d6e147449c4ca5974e30ac17744d59212270c26a4ca384aa09440fc81470296130c6434ca191a61eca64fc6570be91d660a584c289ab1d6426a4c0391f6164460147978f4e1e5c3da4c9d9c1a2fda64dc9bf0ce62e9c4d947d18fa20a0a64ccddf18f9322e6458d3a992f2a8c66689e107b932562e386930bb9324e26884b68aab15ac2aa4c1d94763072648ca3d0dca382a5ffc83f14cb262417947019212283c2af8bff14ca0a1c3808256991f0c2c0494c8d94162f325ffc909141e157c6218a3b17fe20fa645c6ef1a39299662181e914c9320664084ba91cf239c3af4c898fa20942527cc3319722a846238a51149d1e964bb87a512dd074609e81d0990f2ab40e78b2094cf04cc096813114cd312e56485bb1dae208c28e8c4a990b16ec76b4c8395b22f12640cb350d7d148634f8520984330842eb4c7f954633344f0846898d332e45508aa3199a27846344c7d9bea31aa63dcbd70caa34ea63cca77067931de0e183e107be31b263acd53087d31ce0a081ba98e320b45494bbb82222eea433c26301a2219a557c04f155d31be6748bf2824b04140924c6d8ebe0942635ce0b17ed0fee1fd83d098d3117c32b4c67838e07241764c238a1e308a2bac6b30ae926ce4d78b4d136531164df8a1f169a26ba380c2771799199e3e68c4483cb19344bc86430e02199a0edc1db03ca120a573c1ef15ce07c2632c6571a21318e6238a5108b92cd632b86a88acb159459a4c6194c6024a62fce0b17ee38ca62dc553174d0cae700832b1c05316651e8bf698af1e645d14c5587a225aa357cc07000a1aba629cd1b154a30cc6238c4f14a229e435f86ef1a0d2f5e6888d1b153a34945eb4c519a9e1052627cc33188e29443564c4d95ee20744e68ed718973bac510c6cf1441200e3a48802898f131c25d4939903a273449c86f08cd7098c0e1866a93ff03344ff4c498a1e1c5a622cc4513ba2d3450f4c4593ba1a42617c2630fbd14863278ae086e72cfc177852106e520be3cc89bf185d18d631a864b0c6107460e8882e988728ec45a41ad835a1a02620c8f90fae23d251cca3914662ae261fcc370daa2f0c3574c3d85de30ee2b6855498731e644df8a3b128530de6ea83dc986b12a4618c48f0ef130be321894c985b1b4436a4c2b8f1a211a60cc50b0cf915fe0e18b0e884b1e5c4a6406380c6163c03184250b2615fc551845105023062614c9210ae21802613c1090f0130962868c238c161ee260dc28115492cee2a9842a96272a8428989c7046d062649289190ce1018e5568063154206243a681c304ee306c5514b11988e29442634af38f4e07624bfc0cd12fd062655681c3031129862e387b883132a8c0c4845117162aa252fc7990cfd1e1e4698a60883b1acc59d41898842229c55281890bc610744848aa6883b1164031885f1542218c2158aad08422a941a38b09092e27041df849b177e10742ad888905e6250c612863b174e2a9a20ecaad08422a941a38b0909362dac33f8799154d06265528aa30312297c4848aa683131144554841d0842108c2128a030f5e229c0318aa108b2154c2ad878715521ebc55089c1077e2c4c588850d02e2) (q (ReplayFast.packedGroup 6 0x5541448b00997b1e6c1aa8c8a846b2a942b88767106e08ac11a8b01051627b2217c433085e0fe410e831c99771f345f7c9bf17dd328e69d843e99431c445b78bca96930df43a9496b92de2d244b546bd954a296435e487b94ee21ea64cc97904721a22617c12b0c862fca5d4c9bf0f9a26ca578caa514b21f6c5d38ac50d791666287860b0bb10a7e2cc8ba881e330bc578845901e22a945538c45053e1f6c5628a590d7a12f25d5c767175520de41b8aa4985f06ec5564af1954611445548b8b1549113628785d881e32a8c078844d08aa2aa45788691154d03c65788aa1154604fc5528aad04c6070c617825704a20a1c2c980f100c62a9c4df89af053e1f6c4318a59196222e45e74bad96d62eb25b3ce0f10092bc65508aa3027e2ab464c8af104c6070c63b87e506862d9a64ccaa115462ab4552813f01e2098c65681c3185e0a1c3db859310be218c52c8cb111722f3c4b2896f027619344bb8c04989f30cc6238c4f14a21be257dc5930ac91be65de86ef126903c603180f08d5b24d435686ef17791b8e57d8518839b1b8c0e686f888372aa46f586e5185907360e6841a96cb024c1848b5c93e72a9c48485090a7523661318c768fc723645b2468f8ab61f8a17acba70d1d0ab617a82ac91b31e4c3d5441b92da27cc46c82f286230c4420d4b5f918a2d7c4614bdb8e922f6a620ca850b4e3102648c1c508f931e61fb8dd518f1323e60983d08dab2484658454f94761b542a786db11290ede1f283e3076d12260de8488876f1d7c1db4c8b934605f4328484b95521344425851f09a511ee72e847a99131d7c2a14c838b8e2f324e5c9cb12e6252a5abc28116ad1d163a285da95af02e456b4c7b953237e2639ce5f08f5074e6478b5c8167074c05948eb91a623aa636c3030c4d30d62d28ab91396251a618c4b10a81308e3bb8ad6982f156c6504c138ab6234c4544c0f83ba0bca5fbc6c1194525f66f08dd512f90e1628783850bb92fd6177863d128506ee03181ba97e71a7449586de88eb126c229445b88b611d2533cc0f14cd2fc63af8b7e97af24646584a9d953a31425d5c571124204dc1b94ba9921214245414b8589362e925bac8a7164615025b3c40d080e11f2594cb2308a52c3e18a845e90f737e4433ce0f104506ee0e180f1080e03c443d8aa5095e2a8423e8343068a2a8c5788c7310ce06ea55dc343068a1d7c644487b90f62e2c5544a93898613123bfc0950efd150619c8540951332647194a4b827e292a378c499010e07c2253c4a718611926790883310121b0440e86f11dd63b5c4e68af71cc238fc72546378d6218dc324863094af04fc6564759828e1d62335c13f0cd528f66ea897c93a7341c68785f518f527267268e60931f295c004497d8d9a31ac64e86e51bda1b424bdc3c9092e2a4a49acd0708d22ef45ec8a7890e7295c43948a3894e123c242441d8b2a1072449cedf12f63b8219ece3f067921ee078845515451f961318c1318d90ab61a182ac8fc70bcc074858882f7012c0bd47bb83aa00443dd4013802600344e446358d4a18d21e6c1c3161d06fe1e681bf131d11b63f1846c88c71f8c3f243db87b61f92188c31108c5116e188845a900b2fc4402483397e238e2411cbf11c6d02ee05d8bf4887f355421f47ef99d62fca3e7cc8315591f1e0e28832824b06e4092475b986a2ab2075c9d301d51c960998b748cdb12bc5c243cb878e050c21a8a02836f06dc3ad41d187ae07420c3c8a3155505be0b78186866f0f2c19b45458f9e19b211dc6b10c9e151208ac113022905064498bd6815301c405440f181e2050439f845901e22a9c0a0859f04751b561ce887a847708ec3a946bf86722eaa35ec64f0409192e0e4807f03d905060a08aac882b044c124414188b203c45538141082a2a841348aa2897724242f0861f0a1e03a220acaa5083a10543588ba7188910565528a59082a193c1024415954a10745d38c4486ef0ce41ce8926847719cc33a8ca482832a9c0788459028216542cc8ca50ce61cfc3a94141954e050433380f082832a9c22c80f102823112102caa50ae22a220a0c0f10d7a2a147348aa714fa29cc6f68cb906ee02ec3e38bf5186610e45948bf31a2a1f2c37684591de61f543ed8aa304762e845628ba90e4a341c5528d1d14d60f6c6a98a9b087e353c2368415153237e43f68a4517e220143258e3f100e081432a82fd12122a841818553051a28f448b8abb1baa05046ef80cb1bea293c70586a917ee1afc71c84bb0daa1e5a102c2ef040a2d8c484885318460f42325cb671212192c3cc8ba70aa60a345e6850f0fde14bc5b186891296082451780e912f908ee22c80f1154e1af455187db0faa2d9c53e8b4d14e62a8460b82ef0476208c078872b0d79208e32588231212214c6118aad037a03a417987a703b2296c5908acd0282219a411cb670fb61f54177864b154a2d64327893516c51b5636886d51c69192e0fb852f1046143c3dc423b8c962d8c11d863093df296432789ee83ef2d8c0fb868898c32c4417983d107d607dc5b14b1192f2192c5b1497d9416171c3d3897d0f6928f655681bd159a32d2510c49708a5208e29783d10ab62f32391ce330f2d1af655380f11d9611645518aad188a32e41bb80bb0f8e2fd4619843916522fcc68a87cb18c2341c68786e70fc61f5c73487d51bda) (ReplayFast.packedGroup 6 0x208c3f68e4b100a20445bc42478c822504123868685b32a9c4848cc084e32adc10e827103e10b1632381d8858712f461e415982b2330a160c98d154d0afe09483c2857718ec33e42b987b2129a06ccb9b068a0d1c1f2847708d6189c2a780d88547071c42d4299883208565128c6e839308ec17741a98a1a1ee40c2868482eb1bcc37a8b53154903be0e4807a81570be449b405181de01440558497068e0f3c2c7874d184a1e6c22882f917362294216866f16ee2a9c49d89090a2615f4589871f0a3213f42e382a3134a07643e384b10ef102ae24b83cf0386114a028c175069a0d1c05580ef0b1e1d34612879b08a20be41a28b9b138201440ba83470aea1d9c2c7879b0351014655281bd042a0f64237862700ae01444928921053108560de89c10f361eac24d848509620adc4ef80e9167a230c3d382f30b8e2a9c2ad84ba80a30adc074805705ee2a9417c84dd15de15cc2b3821507a20bcc2bf821f04421a2400286e905e218ec02882ef0702211c40585b6856f19044bc89468533194c5d982d705760b0416c41a98e9a2a9c48488a119821ac45f6417581de05d42c7874d184a1e6c42e891903522a944288a8110da12c44ef86411382251a0d4c91910ba23ec2c7874d184a15c42ba84dd0476296407484df0c820bbc2838535138222520bac29901de2a940ba83d905f20f940568bdd08a227042c7874d184a1e6c15b8c250f36249449081a8856f0adc3b1876b05722cbc4698567121a240c26e85a511062a0215cc3d11502251c436864109620bcc2bf89df142e222c4418696856f163c3a68c25115e0f44540894710da18ec32084b113be12f444588830a0e14d214cc0ef02ea0f6417c83e5015a2f7422889c11716163c3a68c250f360a6452c85710ece163c5028b1f166e0f443d389470c82171a14cc9250353194c1c9835512220aec42982c307a20b6c4a382d70c82188c17986e90afd05d617c80ef0b1e1d34612879b1382103c0d4840f05f22704077858f0e9a30943cd876714ba070c23a817515be0e4c4928a0507a215c44a08b1f166e190465741a9954a06f423a84b102ea0e4c492829912f225dc4a189df0b8e18ec0d484bc85331e6c54041a98a0e1ee20bacc250f36244442983d1150103be2288cd105f203bc1e78497114a2a9c0ba834506860d1c5cd842d138e19bc1fc82b701de11441e782f902ea2e6c21683f9068a0d0c1a38aa703520f4c65f82f70aaa138465241a988a2334417c80ef092e2a9c0ba8b9b079e0d0c21683f90ece2e2c0e18a590ae2271c1a3833905320f3c24b848508a20be45cd842d086611141a181230822228c25584c310f2015c1cc8bb3156e24940d48963117d0a6608d89250ca60afc16182db05ae2ecc02980570986309c09486f30fd20a6215bcaa5037a2ed431983d3095a21e417b805700720e6428a842f0e8e30ec33e863919490a665e5831c823729645c585710ece22fc3d881a505321ac434e811b063a277c32687110de50a662b88a59117e1d9c11686bd023623220d4c6f30fd208ac18e417581de125c1e781c308a5046e5538511125a284c4808299167d03ce4a18a810c760a9c59f8a1310a903be4348cd105f22e2c52c823b0ae21d9c3cd8451154e274408d80ef19a221a408d8aa713a20be45c5845106720d0c1a38b9b057210b416284410596249407981c710f2130c1c68057106a0e7c38c85b681e71e6c66882f910d2046c1a183390572114455389d1068e0b2c492891512460b14220823b0ece06a417c8451068e2e6c21680c31476126c55389d10596249452c8b8b047615c41c68773073e13fc652859f0d66155c44f8175112e10f40ec80f30f8906a64a18a81152a272c4ba8b73018618fa077c40f0ce224941d483ab074a2cdc3d387ad167e284c0a886011996334c66389d9097a142c0af89010a32220c44382b7058612e454883330f36123c24980ef1502256c1e881a909692a465848453038a08b437b885590aa0bca0d4c309035127662b88a1314b2276415283d10c82250424d847516120714548471981e610f231fc66f154e27443cd838d0ee61c6465e84ff0faa269431f8b3f0e810b2e52c8b8b047615c43b38b3709be1ec459f81a51731046e55389d105f2296411d85710ece1e6c05683e510f20ddc15c82cb0236333c3388bdd124e24941d08b370f5a2cfc0a88b99097a142c66bc15f0a312e662b88a1314b227645cc4ccf87ca274417c8a59047615c43b3847708d60d1c5cd84c3199e1df454a80d9176e0e3449284df11922cfc5094cd3818a037c18f4ccf85ee29642b88a3b01b20e3449284dd09be225c1778b3f158a227a434c1b715490cd642f8aa713a2250c540863b097a2cfc28585190e3e057c43440d980ae20d401c80d701b2333a0d4c0df06660cd42bc8ab704fa0bc413881a899a321746208aa697330f445cc82a487f725cc4ba83fa999f029408a81ec82eb09cc0ba81ec9997016c02c85fa997f06f43198203197d332651d8bf4998f1ec43d7831e997f125c1fc831c8ca7031406f86228833132432987ee853b18ec4a141a983520a720a8c767083102de05b8cbe824705440e38123184d33163d888be90a316743a68851184a0f425eec3ab17b91eae3d58a9501d1330e0a882ec99832a9c28989c7174e1462421c059075606944218324997f))) (q (q (ReplayFast.packedGroup 6 0xc9e193821c89ef022405244e584e62c5a113c093044e0cba25cc1970252009c247caa50ece1fa2138caa302861144138426f84de07ca08dc11b1559122e551845100b212e2242caa70f320f1655389bf0b0d07ee0fd884d078912060428ac706cd111609f8aa28867208c7258e61100e2bdc24e8e331c8e397462540f3954604fc079429989422a8c6668cd5053110be6878a6b1a561e8a20dc07100d60d7a20cc2fd0fae17ca1fcc92512320e3a1e9c90b154d0dce3178372876b10e42508cd518de344422e814104690e863bb865c87230e7456b4335955a125c1e4845286672424609432594162c7a16fc84115fd0b66096850f17c10b5668e8a788597242414642c59baa106a160c563082d06ae66f8ce11546279c0d5426195521f344ee826084e3068c029802684c32aa43d78921099908d621c84a119aa31bc22f865713a6341c23483b517b20fda028c2f900a107ee37f884f078906e62d382ca835b2a9c4e886e2823712bc24041099212144c2ea405180a22ab207ac5130cc9035671f86ed05b5014606a874d046a01441e784510cde22940aa842d16ee2a9c2898909162613bc14681fb05b22e9c3c68793097629b460740d585aa0b7c0aa8235038a01441e784510cde0d141a188a5085a2ddc55380d50e8e1a7435286a7154a0c7417b850b05da06b433e40d580a211441e78155085a10cc5bb844505be0d0c3378235038a125c07a81b910f20e6406a84f709162b44256827081eb014424b8451079e05542168aa716ee229416f8343068a19bc1a38235038a2a943b386b90d6612145d384b1066a03d402d805710c2098417640f5864a03d43a1874f154a0cd402883cf092e08d40e2848509621acc2288155085a2a9c35c8ba70ae22ddc33782df068e04245db83ab0742046c3d883d30349046e0ec8b3712460b143238ac510b20b02084caa506662a9402883cf092e08d40e286b308a2055421686b916ee0b7c1a18345068e24945528aa7063a046c17b810886671d0c3a7833500a20f3c24b8235038a121425886b308a205542168aa70d722e9c5bb82df06860d1433783470666248c1628ac504c21e34176887900ae00e43b98ad2866715c43b38ccb117e05443d88827176503d60618b01073209ec14589ed01ea0e4460c831c864b15c42288325124a0eb46658333117d0c9632c832512423312160c78d05810f4e2a287a915890b16553850b10c2148c48087b110b20b12084c10905d90cd611a86b3154e1ae416f83470b46329218ec4bd19490b7e0288497046a07141e7845285af1a7455284ad192109861828ca4846b0b5402883cf07a6114433788a502aa10b418e845100a20f3c0aa842d0cde0f4c16b82350e8e2f4442286ab01862a9414383990bf20984245832d13d908d60db82df068e0b5c0e1805104ca11441e78155085a2a9c55286bd018615c452c8399040a04a461384c3046a0bdc383855719490c7655389090e9a144c1468b77079e15f418e858f07f2179c2f687670f8e2df43c98aa5133e2e9c38f852d1436178c2da432d875212b43b042df8386014424b83cf08a50b5e02885a305ae167c5538ca5036e1af216bc497079e0d1c25e8b090d790afe14382be85ab21746208aa685971d9c56a41039232040a152c9c109c90a6e4e78ac2848f18ec4a1410394260a92028c10300a21d34553890913a21e64289871f0b1e22440ee857d07a62b0c1d282b7145e0e7c21e884f14a6282a081caa700a224243a685130b1e27443cc828d10be10bc3348247073e160454040f38342066206cc579065a0872065c14310520672028caa700a221746204051955a2a9c4e8879908a201441ec83e307ca21e407983ab01562edc3b98b9b0986036406581190a2a0b7c38f853b10862a1c06482d681e701441f183e510f2114407981b7154903ce553879913a20adc11d80f3068e130c16582f7124a3294359851081e72a9c4e88671124e24941d084190595014605b8051036e2a92028c1c30ece2a9c4e8879900a211440798aa70f32274415b8a59047619bc1a382cb124a14443598ba7194a168c2818861087a148c3d8848e81e719c423a80f3124a250c39682cb02260b5419a810312161462079c79913a20adc3b3857114b219c423a892515021cb41658959053603cc379451990f20e2a288c7670ae2296455380c30ee613fc652859f0a9610f4288816f0e3e05b4302450d8e8e191434144e58c8225e434444df8aba2fca26ec7b10c4512ee46d8aa681bb31ac4be832b01ba301c5de44b9851e1dba15dc51305750cce4138332896b04a44b244ab98ce2882253caa712122b04553448f94b21e1a23bc7b10f5e0692220c3d1074a1a244368641096210f60748af305e510be44588830a690e3651d838c8833217c553879913a21d9c11d8571097a2cfc09b8cd702a1103e5528ac504090fe62c7874d046e0e7a13ec571154906b6089810281ab114417c8b9b085a10cc2228343092e22940dc81bd09ee1d6c25684c310f2015c01c83990a2a087413e89ed04e20e4406a81ac87a72a9c3cc8909134a22821d2c3d112922efc2a4439f8e9a29821c6c9d10ef906e60dc8bb486ab180c5a185fc869b2424289853a863b1d3458d420b8416080c18e415982b20bb402b84e4835706ac178405180a22ab2199c7b10a8d0b6e6ef86bb1bf6) (ReplayFast.packedGroup 6 0xd433a89e11a22067c373845d06de050421f846d02fe12f47158aad1e4220b44ee8aa91bda0c1c6ea8e0114ee20046fc85f11c1e208c40486c1194e2bdc7308e3f1c9505fe17e8aa70a2a0df42b688e0809302d417e804b049a09142d4823f084e0e1c73480c3019a1d7c03b80490e6629cc53e8aa7188a11644ea8a02809301dc03a842700920f84556404985fa2f540bf8aa11546067c0248a1b10062a9a50dce2b154e30cc21c84a10176002c14c8d150f960bf45ea8a4f1a221b9c6668cb915422a8c4f08c63028210fc236836f1de63adc3338c45155237b422c8dd5078629dc1838df91c021fb470785f1104620243608f21194e2bdc7308e3f1c95280e1e1805b14062cf430289ed8c1227b2501c5ff0c3a27b63058a0b146222d24f5c4591631012e0258aad07aa0f5c3af49e793c208d24efcbcd0e4217fa1f7c3ef07ea07b24ecc0e3064110ce68382350caa131c5228c59086514d62898534939f02d401782ec89d7242427549cb8ab22f32334caa10cd21fee4e88645149119f63fd87f90cf926ee52d877892771eb44b4404b80962aac1258bc48147028c04b819a8c732a8c0d186388b4315442d041d18a2619f2083c60911a632aa025c04b020e092c55680d103a2130c42c49178302245c55341d183a22a8a083c9bb155a012c125849712762a9434e80d1049a092c1028129020e130c22949bb84962ab424b804b0c2e033406880c3049a16a449d89bb154a21bc43b49bb937604a408384c308a526ee55285710ece081437987270e2a1c441798c050b8e059c3dc493b94b61de243bc131025a04cc52c843c90df219442c44f3954a1c4443b404b81862ab411f85a904962a843a68aa710de24ec044849703da044c2774033806613cc027804a936b18d421e49af988a2a9a4d5c9250ae22c7a4c9c56d154a1d9c52c86b304591dbe6668aa3186629445e9431196b61c5a16dcded1bf21fb471585f1155237545538ddf05b629146fa8e531caa0dd441188e50622174671981d318d5113e2e8876f0de50d3652d8b20865b0d345534109913a1d5c2af8b41021106b628581ac850b0a14227832c931f2ab452d8a590ef2073c55243bd955220fc4c483bd17c9066e5518199159e066a317c62f155126362b889190ece169c300497d93c62fac0d5497b838628aa4b3c66f06962e1c551462f93ba18bc4d7496393ba1e920eac1d5020d256e47484d092832a3c28a4523810e148a0ebcaad03ae2312269c84109a524de1f284c2921b2aa4420899282372ab424a83c9023520460ae85428a9f3adc72688110a9e2fda485c24f170e0a1c56e8aa491b72a8c094864d18360f0a46bc209128d232623f855909a123165568b29090522fe125823f03e11e2e28b878a914718440584897834e001a445caa10cd219f2443c26315d118ce52d8a590c662a92437c58f113921ae0288aa087230ce41c848698aa22f3223fcaa708fe1e7a430c27313d5216e0a18a0283df12940f7485994422ab242ac65513762a92428c58f0ab6242430485130e9a178230bc4970386185a347c131023e04bc347425184ee1d24128416186960582426c7d515e118fe31f8aa68fc72aac48487e282b3056455141a983522a821ddc85d18050dce1be8372876b0eec1da42d982560b6225dc4bb1541037606e8aa8895712ac5564847996a2ab2417c133185d0e161c28aa68d7728ec41745fd8e9a1aea087c10f0bf917e607d85f885bf0b7c55342b985722ab2091c3e10245141643185048a831504556484596ea2ab2421cc17155520d642f8c2a8bd32ab42f4847c90570bec4b3429b8eba0a6a413c7151941202e3b6898e8ffb25ec55642ad87be0ab220ec86308391eee4318c3a801f003c3dd45c1922217021b7c36f1ca51f1e00d801503551eae010801d03551ea65d582ee8e8b18343a247a393aa21ba3c6ca8f172101e64ee89b480c3277465d4031816a00c403c4037864600dc18c405f80be018457342c18a9a0b0235ac82b154112c625886b48f0f28f4553408381062e4a3bec74d18411dbe0e284b108f91d86185877a8eb728bc51a8ab88e9f0c641e180af00ee1d7a3a1c3d1128d0c865548321159e0c8a1d2c9c107490c3646b89150619012e02581808e330f3c452429185222292363c08106bd1b162e385468af72a844e385130af51aee13b8c148d731b1c3628bcc8bfb2a8421589c70bf91aae1cd839703411a5e3fe84d10ff20772343c79b06b90dbe72a837506dd1a0e1d483928caf050c550463f85de2e9c349850905a6171c2ec41a595520be40d2463980a6135a0d2c451034917f631c8a4883df02140f74371954e13443e68c4906e111fe598847e8bf31f6c1be886a8bb72aac24c833906b916d642e8c408b0f27744d54035833200d41e1457f857e15f657a81928ac70f3c4ee8a288aaf1d242ec85db0a1e15641e8406d80da2abc1b24555954a1bfc34e88368623393440886c1103a1efc18885b30d9e3bac76b89cd15ee153e3c08e628a972aa44928623159e0c822a4c49b1611151e3dc85df0bb20224488835c8a77099424c81c3162d148e0e184990149137646284dd11851466258847c8a2b1e3c423451181860dda281c8ff141d13a63768e2a828305044e943b5876a3142164c089010e13a215ece5f1591046608a82bd0592046201fc04f007d)) (q (ReplayFast.packedGroup 6 0x2aac024824b019e03444168c31047e00dc24c81ed01122a7c3138aa9019a030c12682450b5203dc22c863901460bc408687ad09da1e3c002817f0b8e25e446b8968814738ac11f80370092092c5558499153e341c3e480c3186610e425080bb1a261f2c0668c47053210bc06880cf0c4e20b43b789d3087e11b416085f1199a39a402589bf1546278461881ed01123bcc76581f315523adc12682450b5218e43f8836f05e2016c00285f901463b2c6f68c4714a238ac5558c33043a341c3e48439094202ec68987cb14a2311c14c842f08da1474765874d197208d454c8e2b1d6e3754790833c843b2f3433485c7041219042078cb9046a3c842a08a99040638fc6fc8d1d086503de3a98c4519361cbc39b8729179a19a4305860907a225bc5b182090271038e10486688147341c3e48439094202ec68987cb14a2311c14c842f08da39a428e8ef317aa32e411a8f21153238fc16d403794a238ac55580491a0e1f240618c330872128405d8d130f962a8c025824d048a16a408980750b4239a406880cf019a1d7c1a089cf188e02b40578299085e2ab424c882d0c4e3bcc3028ded006e1ca4390874d0ea21cac5508cb9149e00244f0810b154e274c4df8753087e26b4666845908da08d454c8df90fda29142f888230fe2016c46a852f128e1fac7908dd51c062a242a74037954e012455180c30b4203440678aad0c4e20b402580cd0c0a14747798ecb1a0e30cc21c84a10176344c5288c47053210bc73481130f921f2c75b84ef13c200dc39e866f1972293c666823513a610fc2368a991e4238fc16d40378092044c277810b009626fc55180c30b4201d455580d10682033c4e7875f015a02bc55686270b52092c618860501462aa42d78499047e00dc024811309de042c02589bf1546030c2d08075155603441a080cf139e1d7c05680af155a189c41685a9019a092c3028aa90b5e3bcc6838c330872128405d8d13188e0a642178e691c561f243e58eb7049a091411f8f210a8212b471f821d0112021433489b30ede11644e98639087e0dbc23682c10be2201c3608ca715ee3984725882304fe375453b4037954a15c41f580890bb607c41af837b0736106c07b832101c60bc401b833108b2115c55b875304561cec41b43eb87d62f3433485c70e3626b23f8c319063e135c1bd806c8fb312b43a1c45706f11c6e39d822c843b2aa455584990bb607c41af837b07360874190833101c62cb2051caa915561264089804b049a092c12285a9047e1cbc399876701462a9455389bf09de1d4c4d684590c722cb433480890bb60d7c1bd89d88cd32f343f9860b0c121d0a302c667154d17fe55089c10a0e222a2d0c075154e15b654289190fae2ab406880cf0ebe2e44313800110ea0df40cf452195b604a40cd445d814607d405080a703350b065548ded0126200213fcaa91bda024c61f41f78c1e245430041398f4e0bcc2e381390581079e02d8459078501260f380490e761cdc0fb8ba109da2a9a109c94b168e251a0fbc1f70092079c39b873b02be26b44df8aa683ef03fc2fc8aa683cf2ab41f283e30ebd067e3eb89bf1359050633985208093012448c85a1155a2a140a086730cea1f645478b91154d050654281410fae2a9a0a0c0cf01a2189c4d689bf154d012606880cf0092189c5564049809226fc5534139917a22e430040498b52092c0258049018604e406780d1155a20b40a08749154e199c5e685510ab205fc4d68753174e18d4570863d12a60fac4a382f30fe216620bfc0cd049a09142d4872f06fa326c00084590ebe02d403b8b3d0786016c2ff41418c12182c0a08c43154d05060a089bf154d0506004860b0c1205fc51b814082ff182c30483d1033e182c30483d115561e9c0a0849b14622ab4505833913aa05fc241419f8b8e190c4a489471462282c4ea89b316c6084418787eb154d0026529876b13b600220bfca5b12dd050645a8aa68273033c068804b049629cc53e8aad105a05fc0a0899702721824305852f0c0a2aac19c819f0f4e25bc52d8a2d116a2a9a0cfc52f16c6171c32182111292251c5188a0b061e1fac553413982fe05044cb80cf01a22ab44168a7d14e61ccc39e80cd01861d2402585a9033e1eec3ba87b9120604e422e827f1102223c1778ae103ee255c4ac81d8833f05fc0a08997019e0344556882d0e661cf406680c300921d2402585a915560ce40cf891110fe288c2ec8aa70aa2143c63082f4833f0e4c0cf8925015a18043af856d060a2e9c553419f95560ce406780d1105a0334024824b048a16a41c989250c0232c42ff85730ada057c0cf82130436119c0f3835c8c0b28ec5df8b8f0d11117651d8bbf0abe252c46e85a5180a059c1e8871b020d067e094807715c2239a0bfc9bf154d050602489b308b227544ee8aa715522a8c5568a7d14e61ccc06680c30e92012c12682450b5227b45e680890aa2157c55580b506722cf42d785ff00b61d3c1e184d706f60ea403b875f000202b4334849106b902d6066824d048a16a43008605124a016c3a740498096093412285a905fa02d4017842700922e344d98459070e39a406780c3019a1d7c619830500ee05043998a7314fa27545018aa6828310e425080bb0016311c52882991a2a1f2c21382fd136611647798eb717aa26b45508cb918d22a8c66683c30332) (ReplayFast.packedGroup 6 0x30cc21c84a10176344c3e580cd188e0a64217804b019e0344416830900de1dbc4e9843f08da298c1fe8adb016a0fdc54c8ded1bf21fb42f88a45104620243138ef301a6033c068882d00de0ff46f680491a0e030c6198439094202ec68980cd14a2311c14c842f0b52012c184876f13a610fc5318aab15b602d41fb8a991bf23334038806b00ca02243768e290c4e3bcc7658aa31d6e092c12288231012031406a8aa5042e38fc2378e4b1cc211846538af71cd22a1447d885d01be1df44e0844081bf34745528aab0dda38a45508cb913c210cc73485b5154d035655480cd019e2a8c12682450b521d9c2b889f51962332c0f3845900ee273c3a740c59d6e0e0c06240b581860334623876f14a230cc0248d0700961aa468e80b1054a2a8465c8c7e80e301bc02480151556012c125823f01be033c068882d07fa37b4554804b15b60124531830915561bb47148d07018630cc21c84a10176344c0668a51188e0a6421786271de63b2c3e487cb1546093412285a90ece15c40fb80b112f20a945b18969154232e4527845913b6275463f89d307ee10fc54c846d1bf21fb452285f11046202479080710e7629cc05a407181a6332c1e180710f6238a4555851d1d6e0c641c18e691baa035206fcaa50af2028c55340d39d6e2464062ce691c7e32a205ac03b0df902c62d480cd0ae21d9c0fb80cf0186093412282f30b8e3014509816712461ee461b8b6308b2079c05a807180ee273a037c049018608fc2d4824b00960344067862715562a9c18489bf12121e640588221046601c4035806f154a2a5c3b3841d0c9e01a441b40b18146022446583d1128e315c089849b153d028e0f881f509361052034cba70e761cdc4d6404f81860124125823f09320ce4618804f002a007c0338a9f158e01a40428b2d00ea00dc0588a97154a1d7c1198767083a000405686f3106e1204326864f0e4e24444fb863e809f033c068882d049630c41268245009e001456d834105e1013e02484991a0e030c6198439094202ec68980cd188e0a6421780cf01a220b431387c90f962a8c025824d049609142d4823f009e006c1b781af13ba2aa43b7809313a610fc23682c101460bf44e7838700ea01dc5538dd503da079c53b808904fe20140628aa7137e37546668ecb0af627840698e691bda14745288ef3188e3adc2898cb9046a377c6fa8c6b0c91034e19e8e691de63adc7158823101238fc3608e4b1cc22bdc6538f20818b171c60287211799028e55381af13ba1164027801b06de0ce4024849901860b6c02589bf0186033462380cf01a220b40d7876f199a277422c804f00360dbc024824b1862147452886271de63b2c6198aa31d6e16a42bd89e10492028c3cd80df018a334c32982b70646016c65c838302a239a468e822a81472a8c2bd89e1019e0344416804b12f226fc06180cd188e06bc3b78ccd13ba1164027801b06de0ce402484990a3a29443138ef31d9630cc75b824b047e028c2da8c570d120a94734886d022632e40f9822b04063472051c0cf01a220b4024824b18620ce424c8245047e00dc05181f30f62034c111896906c604a41bd839b072e087407942db8b8e0b6c1908721016a15c45528d1d0096030c0668c47019e0344416876f199a277428e8a510c4e3bcc7658c331546012475b87290e9a1cac0cf8aa1197239a44f0822a868304a4071433d97f62a9a190c5c70186012412585a9047e2f342a380890b9a143c0f682f310a600da16dc0cd049616a411f80ad19a6194c3af805b00ea2e944ef4249954a264c3b38571045a1cec39b86b1174e26b2115c6551a0e1f2421c84a10176344c3e58299085e274c21f846d05821aa41fb8a9904fe201432484c718b108762568378835f033c068882d049630c419c84990c4e012c0d7897916c625bc10487b10f5e04e455389bf0af6251c344879b014506be2e38aa701860124025824b0b5208fc0d78bcd011207b40898037113609220d7c7290e561d4a09cc2fd135d013e06780d1105a01241258c310c4e03340618aa3049a09142d4823f05e2000c09c875f139e02bc027812907fa2aa4029803f02fe04344b6404f847e16a4122824b049a012455180c3019a033c068882d0c4e30c409c875f015e273c001803502fe043407b896f16221ebc1798aa9033622bc027854a807f116426b803f063d04360248499019a030c12585a9047e0f4408680890ab600dc0f6417f8e5e1ccc3a98aa68273000c24c830500ea01dc0f6808901ee25e41e885c7021a1c845e68aa6821b159c4bc85c7115e07dc4918c37179a2a9a07bc035000625bc3d787ad1552066c0d181af15421d344e0866f0d0a26c41df85070e761ccc09c82ee806b116401a40e38f4e25dc4b784590069028e553824b047e012401b8aab093207b404480c3021a028c48c8a850ada23fc3eb8305178e1e32051c0cf01a220b406185a9049608fc0248037155612640f68089021a2f34304804b0c160f44122824d15462aa454f8c3101ee171c0f98627019a311c73480a30e761ccc55585411e4226fc618851d1de63b2c6838c330872128405d8d13053210bc71587c90f963adc2798655040638fc68e8a9b087e11b40718d0708b218e43b7836f0d5231e2071cc4501c62d8a086c0cf01a2189c394872b033e028a07bc00510521482051c04b137e))))) (q (q (q (ReplayFast.packedGroup 6 0x286555897718ae2a9a04dc2f301362a9a04fc9451502252c5c686b481372aac2ad87991212210c33f886508e902663a489ca812f0ad423f40918252083c102408f83a22a82046c16d0f09022e3b385710205020e546837d17b501c62e185b90c3d01be55287670ae208b2035c64d00cb25e44b4403d807a2a9403580650496020c2d4804b007a2a942b88767019a07dc037822d0e760024038408395562112032c64d00ca00f455285710ece296432686f30e2208e417b80ff045a1c9c39d848f1326000c025824b0b5208fc00485ff01062aac03880cd03ed020e556833f093204140f94071954a193437987090e1e29a464c406f807a2964552406b8c6e2a92032caa512f2264c52c893b05dd013e33a8a8e809b2a84289867a80932ab425785e8808f2a4c556403d8006012c125897915462a9c2bd80d1155a229c01e8aab098611d462b403f937e19a42a88ba6807b048442b40378a120cf201ac1a70d1a2a8200ec2ef007a250200dc79505e5000e0018aac8033296420e8bce80072a8c024824d0496091411f80d1019e189c001801d0042006c24c8047019e0344024824b003630c424c823f049a2a8c00180350042005c31382450cde00dc3a6801b047e093402580491546000c01a80cf01a220b406686270186092c12285a9003201344bb810d07a21dac3b1803f10a500de01b81f3179615e405380a1154a1d9c2b8823b0dee1acc0cd862e808f2a840858829154e07cc33380a103362aa201fc90300dd006e11f824d009601245518003006a033c068882d019a189c061824b048a16a455580190036011c02683d100e2214c117890300ca08fc2d4824b049a012c0248aa30186033c068882d00062aac12280cd0c4e006400d8047061601344bb839f0a0e01c4117801d00ea025c3af803f0002013a032c1f308ce04743b38a050e16248c037404f883a0722026c66f006a008400b830b0d12044c31d804d0d1218ec185849b08ce2efc4a5811d073e1e4420e8b70809b07cc5e58579014e019455282f3083a2964290862e808f008400e8aa10cbe042c41489170112156c55380a507a203aa01acb8d1382197a00dc021003a005c394874d0e562a8432f810b10522e340c086a3008e2aa4026845d0122022a00cc30b025a182c00c872f0e421d9c0d48aa5023a042c10f846703e50066602805b02ce027c1cf87b908b2197c394872b171a26c2001c0c3019e034441686271de616a40278aab000600645528d1d0036182c01a87210f72143c55340358b52030c0668005025601246198a51188e007c376804b0a3a3b2c75b8c05080a059c0b58ccd0ede0e7c6708cb904562a9c2da8e68803701240618019154a000c002801f009e2aac025801b025200fc112807100ca0bcc1048689137e2a9a00dc0c3019a00645528d1d0006001400f804f1556034406786271de620b42d4803505e6006c1fe840500d624843b588ae80d7290c39787210e661d8c42987010d45006e00d8851154d006e00c8aa51a3a013c5558003019e034441686271de6007c02480c3186603345288c47149e2a8c55089e11972012c28e8ecb199a006c55340658ab6041a01fc0cd019e092c122821b04320264233809b011a22fa01ac049018630cc0668a51188e2aac025851d1d962a8c4bc82a516c62a8465c8a4f13ba27846668aa700371bb475b85b51cd208aa00cc003000a007c00d804f15561bb471480491a0e030c6198439094202ec68980cd053210bc06880cf0c4e3bcc41687c90f96012c12585a9047e296479080f3003208fc2d4824b0096012406180cd019e0344416804f1556000c07985710ece0014126824502562fa460280b100b6146c0b381290c9e12f41cf81bb0785006617982a50c9a293c1fe80b513a62aa435783f7087e024c54c846d04fe1ffc40288231012031406980d48007013c55580cd019e034441680c30092012c126824b048a16a411f806505e200640798a590106000c1e882f3054a193455083fd16c6038c5544019809e019417880031556033c068882d019a189c0618aa30092012c126824b048a16a411f80df006a03dc11f85a9048a092c126804b00922a8c06180d1019e0334027806505e2037c01a8003105a189c23381f3117e01d4044808b0ebe273c04780af0032026410d8129007e05fc4b683d10ace01aa07bc219042e04a403b85730ebe273c057803f02fe25b41e8855b00d503ce2ad81070e2a15c43b381f7140a156c083871312461c2c534806f0d12044c0f9849b18ae2a9a071c4590c71020e1a08ada80df30dc2d2885305ce2b0a035c8af124601aa01acaa500062aac4168627044a01c4079808303fa038c01a80f7162201ba041caa5010621b2079c00300e2315c553406f80de0bca06fcaa5009e019417880031556033c068882d019a189c06180490096092c122823f14b6037c1128071010621b462b8aa681bf294c52d82f10006033406780c31546093412582450b52086410b812900ee15cc3af89cf015e00fc5b183d10ab605fc0354083898611ac03a8083013207b404d808d811a022a038c97712f20f44037c5c70ace1a3a035c97712f2171c0fb8c37179a2a9a01fc9dd1552014c01f406595560124025824b048a08fc00a806b14b6296455285bf0af201940518aa680d73c8455586ed1c52012468387c90186) (q (ReplayFast.packedGroup 6 0xbe438c47539a4a1ac22c1c2f90b051d46482883d0e2d1d3e3cc8cc88e97126c43e42d585f20b52343c21309361a1a315c87906ed155e1b5806b0ade18aa16dc9bf034e1d2422685d90132135c2ab813505e6084c31a82da8e87088c1e0473d91fe1cbe3eb845e8e57000c5538aad050e1c4c09f88868e5304840c9472798f61b422fccddf0bf11c8652884c88ccb05ac0b386648bbf319464f416982d2177a38dc7bb06391c5631a82f28e272a8432284ee8e2329cc26a45f989da17e20bec1e902f91c2e55086450bd1034e0b4816701a511360b4844c8e0f2a3433045df82ce177a380c0031a8d1bf66388aac8df70f6462a46f9954a347432a8c808da3290428346b18caa2e52354cd070b711a8604388168d1f2e9c11a468d8ce626b226bc74910d1111e1cb839b0d562adc22384d68d1710cc683842e81a71d240694685955a319c422466185de2a3c3d686608cf70bbc1be8b588b4316845554669850e1d9c12746639232169c32fc767169d1976028882b1541196e53d89db14a9195e61688e503a5194e24d88c48c93163c33146398dee0e7c37a460796ba2a9a049c093157d13d65b3831f09e9181605e8a088bff035459a45f990ce141c18fc68b1be90c6e18f8b15063517d61e7842c857f1bdc15f81748bd32a844e8808e82330bc4021811886932aac1a4861e8bc3207c40a879e8a2f145c553443988721fbc66681c88b9b0334144824e8493092455140db81b6163c30886288b87126c24145bf92ce1a62212c2f307a210922dccc9f172a13ac2a7c6550a9d16861ce88248aff311c52884788afb31bc51283148adb23dc47a456b966a28942664567827e2d5a286c9d1130d06b60d68aa68663246466543278a1a2a8206cc0d9066215e206cc32701b1153e68d8b348a972a9c28988ff0e2d14f65528d1d0caa14a66928ca2862b0c543f78ccd161d148628d8aaa864713246328323196d146e3cc8a3b175a061a1a9c44906a5141e70888228a0b384441944f59c222012279ce0f106513b654c8dfa83e329dc0f8443f9a7a10fa275cd3d18a113966948d40817702ec68944dd81763452005c0bb0015134e52385f4899b291c35444c9948e344221cc4390991128621c84a0862b0c54264445d93a21172051c7070145020e34e8082814f2a1405344a391922a9a1bccb5f09b90a8e1bc8aaa85330a8c551414982920a62104c2091559123e2758aa688df0eac4d5446d946e1d2a0eac3d703a9037606e8aa68677031c19d422f845e2a9a235c56b0d661f0a004ca7d0011043e3ea883481ff03fc2fc41018202043a233c6a10a09117e48c8a8f11e9117632283d10f3228ec4a644578fa621c428a431192122a842bd85130621112618a84a0888705745924103954a347432a81028883053c5924433954a346c37781028837014432b4415930a1ada205c2630a510fde4ee8a1e87d7221444484fe831b11a40c642c5858a2a9a1e0caa1154e0ccc2bd810d05e50cee19d865c87630be45db43a191a6072c5af419387821164551819315ea27aa1cfcaa3050e04a42bf42d5914a21aa119c087093208ca149c29307621d0a119c1c70df5063637c82d48217063455340e789ca09cc08582f101ce08ca1c4c953129906d60da81df0ded0dee09f8b5700062dfa1bcca3b14bd09161228aac86c706cc27a408d811a13321a0caa70a1e05bc2ea43338a260772194caa50d3a1d9c41f432393c22a8a190c8dd19150c4e25e833286231d242af8be0861f31ac64e868b0da10c265de87c70d2a1aba173c973061d0b7e55389d1129d0b6e3c782ee85970bfc1d087bc8583128c13a839b06250a8e02c853c85330f945fe427f941a177207dcaa101fe03ec4e8850b1115093652d85e8844b1c441128aa484970d1c22942498afa0f0a122c3d90091032622c89dd0782009c18c8aa30cb20324414404f950a24643eb819f172219cc027423f86520c9a11acb07154d08ce02180da80f7070403d41a59552069417c83ab00b203242db422f937e1e3c32d422b8faa145201ccaa7181a00e2111c911124d08762218449156d086e3cd878a80372e0411c801b129500be55385130e9a129c1658ba6805700bc01542198ec20dba10bc3e10545082624b83c90ef107c63f687ff0d1637e200cc7cd0f5e20d400c41d1883a0c720e4c43908bd06ee2b889210c0d06be3a4855f147620ba0d4c1a9154d024652d80908353134462489f0834f1e544bb8212833b0b7c420850f0621060642e8ab482ff33546374139955a0ce4241411d87122494396410d954e144c58640eb954e1f5c5508aa7138e03aa083c1a10339040e6948d3e81eb271c07a40f7955a070c42240f3955237ac3728c7c81d72a9c47f8513162612ec572402b80560c62071c0d1019e20b206fc2f90271035634a897c81a7157c2f040c5999a2a8c5508cb913cd02d62e38098816304a42058968815f0f444b5409d93820272053c7d717dd02961e882f30f2a2e8a050caa90f9a212a04dc97712f2281a01ec51f09a5000e01e80030496229a01ecaab007a2424553403d807a2aac59c80a0807b026c096803d0b52030c0668c210e42182c5768c0481432aac04d8aa7019a030c096803d0b5226fc2cc850f0f321c84602816d0e3d026e555803d01d2012c001824b01362aac09880a1093611d4432898f0879) (ReplayFast.packedGroup 6 0x147c30581ba863f2a9468d86ef0a510a4e256829281cb022407243118ece0ef2187cdd5154e2aa46f586e510f503ce6ef80f285eb1fd43fc821282db29d40b642e7983a2a9a10ac4a119aa085423c87850ea50b7e52d8b208357278c34a81aa85b72a140cf42d78b1e04bc31742d389e60c7c2824231955212dc4b7896504621a5a072cbcd0c220392155c2ab1859008669982251a61007e010801f01250aae08f812b0c0d005e09881330c0d005600a80170125085610a843883572dbc0d542a99baa1e1c366850482db23f4236416782da059c38f424395ee3c8449c423d94fa29520fdc9d5136e0b9a0f3c03503c902f63e780bd06ed075e5528a590ade1bfc31c41d593ba2f8a0e7caa50d3a15a438182be838b08341078248827731ac1878bc306560354356411d8aa20bd2069c58f03ae001c08e81c50d3a1a943538aa5154e2424087831d01a60df417b813b0f3228ec28d8ba3048a255417a413b921212bc2af83c9178a2c8456685e3097e15ec260411d83ae1cac55381cf154a01b452c88e903ce075c48480d305e61e9c0038c43079203a455280030276157c0ea88b71792219424d811d1252092a0f3cb8b155104ee0eb872b0ce62a1409d86a7077504ee0eb872b0ce62f6c09d871b154d075e2c781cf0e562a9434e8a5911d201b455583390e92000c55381d70d3a1cac3398a8517b623fc09d872e83af079c1bb822303aa11340eb82f283cf2a9c552869d0e562964474806d155227743e68be683af26fc0d341d5892a001c1e4833900b6115419b858503ae114c209815304860f0a0e7caa706f61c4a003c58f000e2a9c48480d30e56073c552869d00da296447482f30f26107438880090d7a15c45d3871b106e07ec5cf41cf955a07541348749000e2ab40e78aa71212034c14f87750e36214c2f585e50c6a310c17980e90f4e231c59b8865069907565538aa1138e040400389090e360c440af82a883271e544a641798a260b7a0b5cc9f0d6105a61a581430e1504363dc8b5b0f7502d647f8222814f1ca44ca4007955a001c0538aa70b2a1cac38989dd016a2a9c1bd8712816b2a9433586d4815f33542be40a7955a2aa400386a715561cac0538aa514b215bc47488370fd204a405a8a8d155216542a88aa70e920eac35f816912561e9c38980af0512064a05acaa514b21cac2b787e902522a342ca86a706062a9c3a48713027e05e428881d509ae26542f582ab196226744cb8740814f2a9c1bd8712800f001c556406d954a29644c4400795560ce40038aa70cce029c395805b0e2626fc0a1806d038a1a745528525034e02d4202810d07c60f9421084270eee2b7c2f9839707360ebc3be802680db001c55580a700da2a9c3e689dd137e0ce43d786670e560f3c24a84871612296c4c488e912de1344499847e821b1a74552828f0672016c64882d7095219b40948515168a1aac2118ade816b27744df87af025604bc3c58643016a1dac37d406d80da2a9c4df81a70cce1c4c0a187cd13ba1ebc395805b02d61084490808d021a19ac202416b867222aa086c12f11b61bea05ac78b09621e42036c58f02f1001e5568aa902d60be42288aab0b1e079c34e8aa5038a0ce408680a7154e1cac02d8713137e050c0d38009047a0f8c1f2862b000e02d424d86c9146e28c42e1860f0c1a171c30485e507f627b452d84ad095230d418584b913aa1e6c355896f00da331a11ecaa70e26050c19c82f90b5e114434e8aa5038a016c22982d70922009a0b5caa7137e079c3528ba70cc102d63a48bcd0d96001e4df81a70f22171c3a480b505b61ae45e6887d121e24145a586c302d6001a0f3caab021a2aa4053858f02f32a9c4df81a706721cac3a480030a22088c226817906f61c4a0bccaa514b223a4532410d955a111c55383cf137e04343528ba70cc1043655580a7088e2aa455383cf07ea0fb439583a9154a213452c8c45131223a452c8141154e26fc3898339000604fc11187b905e60f443d3810d05a602c428b81e7047a05e2330c73b0e6e26b2223caab0cc22ab45558aa9014e111c55580a7154e1cac1d48aa502822e9c1558929178919860e28bc4888f2a9c3958749088d18be09880b48a2b016c0948a14888f163c5f68003155a0be42c787190a22140422683c085570ce45528a590e92163c2888003044617cc226892508de00245ff85710f4e20dc4608a170e0a0aac3cf89b91386282a1d4caad1556029c28a833900b60ea458a8003027e0a04493878d04be1f6422343a995560ce4053851500b6000c09f82810be60e2c3c683a904be111e64384a9088d1456553872b0e922a84080857b138e19bc5d38665155a18bc556849506722a8433789c71612158c554858f0a221452317caa514b223a4179862f021b2e9c19c80030446043228ac0030e85029e5558aa70f86071434e86a5154a2ab43308525154e23fc2ce8a850e2611b428a80a713b6275413489ed05b519865428661033d14563e988710a29198609d86608f872a9c47f859d0e562a1433987d717b604ec22f47bb82da2bfa3dcc16d18911e46095812f10f91e360e7825a8f171ebc4ee896f04620ff23c2c4c9144a3192003c0070b491df624881a10952120a12dc2810006096a3bcc4b514291dbe52d85c28ed7296c4ab85c312911d86632853c8ce71a943398bda8e33))) (q (ReplayFast.packedGroup 6 0x137e555854114b62a9c55085130bae0224199822f13a20f1425f80eb0f361e54448834b0856176c17981b1031e0dfc29c8241170e1bd226bcaa70f2a285c38f44d385ce0af21b6caf71012127440e836c85c31474765878705520b9c12186c10dda0b8417144cf88c20b8a266c2431ca60dd437684cc85c338ac17044cd9c560e42255c5c709fa2bca1e5cecb0a3a27a2184cd07196e346c2668aa515420c2449a437b8ebe14aa04dc97312ea0dec04d43c786860d140ae85cc81a7271c06943b39866311c22e856a802f007c00b85fe860330cc1d94123821e0df44d6409d955a048c1e383cb013a0bfc180834509550ece52883b2874f04fc52b840b050e2bea1cac3a7072910966ef844701ba109221dcaa5021e10ec0e8448f8386185c24788268993020c55644c185f217ca25fcaa70fae271c2a543b39a0e32dc21c8d0f154205c41d984b8891f16644658277091d129625289fe89732e545318d070b722e5442a81aa89630204573448f8112271221dcac50d790f7648c87d707ba21c45c843dd92321f5c5c8887512790e6e0258b7e81ab31ac3c3801f002e035449a432f988e37b462783dc84eb09d421d839b170509be55387d5091d03766f684eb13ca0372114c093065e08a413741cd954a2964284850f03a2193c0e6441b9a0e327c20d44a597722f7a24fc0bb058112466ea8ddf09210d7e3cd808911320d7a1cbc0cd075617ca1cac397072912463c38a5103190f7661983dc890f2ab430b8bbb08e7089437944718a7e2ab21eecd07185a007c00a8c0707b911b643386d1003e00546038b94867f30cc623833e87bb29441ee445d986615fa226ce2b0845111e51f84f4886f1b0457b82e39d960b8a216c00304c61f42212c2d30485108e43382428837328c2a7843e882f098c0e18c770fc9104e07487e283df08840f7432d954e1e644e8832c867f29441ee42ab8a3a3baa10ec431043a10b2009c1470025052e1558218828f033c06887ce80272ab40e184a50816004c0a5814715b20cfa055caa9124202aa1f5caa7138e0faa170ce3315ee391c170400180022ab21f6c3f507da1ad21fdc4710f6d0e365e08ef307190fe648d8591140d0ef648c8b4e87771db448e865a836b06d4179417f82fe10e21d8cef30d9d0ebe24a8cb286f71d943b68ab8862b394c1ba83908523127c148831485c72f0428e83ae84cf0b8c133436d85622b2c1bd436986d20db455b42ab85561b6215ecdd5154e1e1c7198e4706222bdc24e881d0562116c12c86cf1dd6321456582bd1caa0dd432b86d886df0dbc1a9c6d906a50ebe40e838c86f732141bd4001800225ea1d4c76910e505fe512817e862b096422d4009862a289400443918bf2377c1738df50d822074158845b04b21b3c7758bc115ee260c1708e551c8e23942e84243900e260c3608242871b0ac41bdceeb08b60d563678258864f3afc19343539cba11ca19bc5bb10410cae2dd8ed8865327344104327939a3b62188ce4d1cc50b9e725880c85c3392c731400b80161f72160c00b0f950ac679087be85233c842fb42599e4216ca11fc089082d08f655e8aa282a31a240a841d78b221cf2008c0110c0900f601e8aa8839f1d44553419d833a2a9a0e3c3150e4104360868aa6837b1da411e41b98d422aaa06cc23f01b105c607d84d282db10dc1604149838e052207dc439099103d607a8aa081a7277451440b98ece163c0dd409d886a1ef442d408383860cd201bcaa9124200f4552869d14b20c42000c09d155a09a40008aa50282107455389bf174e00dc0e84001813a2ab400080b9010609a455240b980020bf45568aab06722872041c141151a1f9a000c09d155a2aac134800080130d4c63740018186000455680d3154a1a742b88767106e002419c839d013a0ddc1fc85a70106332c05c40f3936e27544d9400980122aa44ee8921136626f434d40b981722ab419c839d154a050434e837715ae2a1406f8aa70f4611644ed82db08ae05b433a85ab06fa2a3c0eb89130ad903062f88808817b15c41aa409d80022a84337809d05b62a9a04ec1b9000203cc550809d14fa02f4553409d813a276c55380bd95422704556866f0e8e19140b881cf037a28ec193838d021e03ec3cc845d0a1a2e84469855d05c225d436f82590d6e23ac15182b1018202f20e7ca3b0c8a1d1c552869d14b20cdc037842483732ab4555851101e72a840008aa90cde277434c8b89155102fe5538dd501e502ae486895c81432aa449084f8800306dc00080a1154e16d41bd852081432a940008b8b155100065528aab03720be41488767039e2a9455581b90ece15c417c80a106f62ab448c85a7199602ac55080bf0001073e0038aad0656073a148c2f907222ab20dccaad01a62a9c55487af1242277427c40ab8e8e19bc0dc80c312a102861488a8506f62a940558767155224841738aa51552248452c869d00de0814194896101422a9a173c00713e90a462908aa6839f0e7419c8951072616a41d640ab954a296454280b907522ab41d782f908a20eac02c80ab083619740288aa70ee6073c1a28aa10522269417343af95520ea45c58aa480db2a9452c806d12b50ea65568a8515560e741d88aa9017225440698921099d0dee2888aac866f04c426f432b9232020a0a8c6871291020e2d381508003020c00086848377) (q (ReplayFast.packedGroup 6 0x1a04405826681eb1e644e888c50992131423e8475062e2a9452d88dd129618ec2b8880b0c420b7425e864706f100b677980f5188e0c046ef85f91bea260c57b849d02e20d1c1a283431212144c5858aa90a3a00b41528aa3030a1eda016c621031e102463b882d080e00b418d418f8dda38fc303862118d638cc7238acb066e0ac422d82590d9e3bac1958ebf1d6e125c1048471131e10442068aa5087a188c2b8881882e31e644e888c50992126c0b8418d908a2aaa0c2c1bf0ebd05c648485131616063207acaa115560cb455484a705fa2a9c4848513090a2f7c1e38aa281ab211401ac0350b1e00d45508aa709de18ec0178aab114e0ce406a80eb8316199c55480030169035601a8aa1154e13bc31d802f1556150452d866f0e9a03d42bd89d10a2617642eb8333030a0f4417983c109fa1e5415087db174e0d8c3da818f13f100d65538aa113a2144c01a826f01aa164c2c58693085618ec55887b715450356553803512122a8428984851a8e30cc2508d07017632dc21c842f18ea375424f846303e203ac71485f102e2294462383010bf20674779832d1bda377c6fa8e690dda0354719851d1d9627241b68e3f1c8d035665b8aa1199a0352047caa71542144c4e8826f1212175c59d808e833b00d455389091542144c0b88b0b13a21e6438f832d1552129c17e89a51352267c14d808f04ee1d5455185fd02aa11445528257050e2a844e883bf0ae229644058cb10c4207dc3e28c10831b0e941238c5b1195023e55389090f322a844e885130bae023c2a9863b198105c65508035065a2a9c4848513090a2aa425382fd094a2a8a075cdd51866128468380bb196e10e42178d4718ea2a8401a832d1bda2ebc55389090a26121473489d10f321c7c55484a705fa127c23181f10a3a3b2c1cb88a70a82311c52d8a5116160c046ef84471bea03ac48485130a4a067415285d71122226c05240eb9de603ac13b8aa3199a1edc06a814705a63adc3768e3f048503ae55389091542144c58589d10f321c7c13785d71122154c44689fb087900d66ea8c330942341c24f80bb196e10e421784631a8e31d40f8851d1d96343c5508aa7155638ac2f880350b2603ac7348339114e150452d81710b6202d42e08501031631745548aa3061e0bf477989dd01a633342df834b03922a9468d85cd1816349462384b9007a0c2405f82c51c661b84188877b06d905c601a859302e209dc3db8aa282e32a9c5508513045e00d44e8858b0d2610ac15d40eb8b262a9c55089d10a2623fc2cd8597045e10ac177863b15621edc55140359baa30cc2508d07017632dc21c842f1a8e31d47158aab15422a9c01a827702e20ce44538541031606ac62383011bbe17e42768aa70a82296c0c68ef3154e23fc7348dd518661284683849f017610e421784631a8e31d40f885f10a3a3b2c05a80eb028e04bc08f8eb70ef638fc121418d955209843e689dd0f16034c4908be706962da44574171954200d455588a7033a150452d8aa70a2608bc4e881b11556126401a827706722a84453819d02e239a4779854114b6375461984a11a0e127c05d8cb7087210bc2318d4718ea07c471585f10a3a3b2c55389d11c7e063462383010bf22a8c3db81471d6e090c7298e5506ea23941c88ded0f160dc20d8caa90f9a258c3c583fd01a61c5c26882010856153464a41ab819a0fec551418d819a0fec55141719de62aac2a08a5b1baa30cc2508d07093e02ec65b8439085e118c6a38c7503e238ac2f88aa71542144c1e2879b0f2a2a8c66687b7019a051c1bf8c471d6e12041ae8a51060205c404485f91c7e177417385c70616278c3c5809308d206346f680dd185a38cc36c8e47062231cc267419d87c60f94214837a811b2f0475f8eeb07960a4201acdd518661284683849f017632dc21c842f08c6351c63a81f11c5617c45558499154e2a84289803511fe0ce4453854114b602345558aa7006a23fc45383391222375461984a11a0e02ec65b8439085e351c63a8e2b154202d458280cf01a2311c31383011bbe17e42768ef3154e23fc55580b5028e3adc7348dd518661284683849f017610e421784631a8e31d40f88e2b0be2147476580eb025e047c3bd8e3f04850236187818b1de62aa44b189dd0f9a39a428e8ecb0f161ebc490808d0ef638fc1218eb707e61b120c5c3e307ca109c3af850081d73bcc4888aa711fe2c1452880b5028e3adc6198c471cd237542508d07093e02ec21c842f08c6351c63a81f10be214747658e3f04860b841ba81ab199a063201acaab154e2a844e885130666150452d819d1556150452d8aa309be39a465b8c33199a072419c8aa71542144c2eb822f1baa1284683849f017610e421784631a8e31d40f88e2b0be2126428e8ecb1a1e274401a854114b62a8c4538aa1154e0ccc4e8851307c60f942148a010ebe32240d98aa1154e0ccc28985d7045e0f1425f80eb0f2a224421589a112ce0bcc0d8818f031506ce55285990cd213042b8892509ae32c417989a1046d00d67798e3f0366278c32089fb046e158429c82410b7201340d8818f069625b437a8b1d1bbe00d44ce819b11421e2c2fc820f06be37b417386f9057906ce5508aa70a26175c2ec89d10b32171c255879515b606cc2968cc0833b2aa43e689dd06e2067429c8a8a89d70f8c1f2875f0981) (ReplayFast.packedGroup 6 0x11bc32f8cb10b8e1164002803b032d00be4d98459005e38fc6ea8013154e00743338ded1a0e00b40c680d51866128405d86e715462784666845d08362ebc24f846303e201747348ef30a820ce424c87670b1e1474765805b00ae0eb42f983930e021aa4223808d04062b9c02f8359108e38ac045408d9baa30cc2508d07093e02ec016818d01aa1b9c231801315462784553801d199a117420d81f10cce37b45d7805d0ece163c02d83ad0be61c0435484471bbe014c46a860b0d5e086407f80571c7e327c7348ef3114e0ce424c8a510a3a3b2c68d843b076606747158bbd1d6e11b426983f30d8e0eba017c1c51a360ecc017892508de2a9c4df89b30ae21984075820512be05f2017cdd51bda30cc2508d0701761b9c22e841b175e127c23181f1193e39a43b3858f0a3a3b2c5538bb10be60c6408687010f621aa406e806b1bbe111c169877b13060db47238e331c6a38ac017832e81173adc041405d80262a9c00e858f137e23fc54287d705b61a3433a845e803b00b40b68013031a2a8c2288143114e150419c84990ece163c55389bf003a16bc04581a300ba12b410684a9041e041a02ec1b1154e0634009858f0ece229c016849906722a8c00e81a30116150452d8e3f00ba37b438c8eb7083e11440a189e11baa30cc2508d07093e02ec06a86e708c6294468d8d25199a11741d9841b03e22ebc2f8808d124a11bc32f8cb101d6098c2b88aa7137e05f44af8cc7035605d40bd82f7104e12c4581408d80ba37b4734851d1d96375455385f317622ecc380810d0f6211b406e806b05ce38cc3bd86c11392391c40e8af7159602320d8c18f1c5505f655389bf00d623042e3879502f906ae4af87ad081d068e4cf8cb1124a13aa045c49906722a8c00e88a70ece163c02d83ad09d501764ee86d4803b15c4453841f08a2050c2a08a5b0ece163c55389bf11fe2a143eb8663066224640e288f50116098c43a863700d6193400e8cc702ea0bdc0bd882716062b9c02e8194833b349468386a9166a10920c7c33d0a1210ea047cacb011e0a420c6c02d0cd62a8a017ccb9047600ba0b8cd0718661242092c2250f3903de734843680ab050c1f183e502da0ce419d82cb0eee0a3c313839500aa068426c8778811724644c68aa711fe15c42c785c701161e5450b88ed0f3d03d60c68aa2814b020c27482428107375455385f9062a090a01dc1a31052209c0428ac700ce228a019c26300060a0a00dcaa7155624243cc89bf119a1e7c07482b50b5a19fa009c02d002604fc5514013805a102c0688013003623640198125008d00ce0198aa715561e644df826311b22a942b88cad050e020c1a18abb082e0414094803b195a0a1c24b89bb090d00ee46e849b137600ea041c08308ea2372019c8d9154e2aac4848799195a0a1c205859304c61f7c4df818501d200cc55580e904c60d1c55d8c090f6604145c2403388ea19fc2ad84c506e209f45528aab01d22a9c4848799137e098c04184750a322e744a1894b082619fc43180890ab607d417982b5054e16043cf8b370a260bf45d389250066209c299401b805a006c5ab8aa2807711cc0f9401b954a004c555802d195a0a1c55389bf14b215c400d864d0de6121c64c401b80262aac3768aa514b2341c01682630fbe035468d8d251866128424f8dd51a8e0f6c05d86e718ea07c471485f1154e24243cc8a51195a0a1c20580d1019e164c4df8185006a03a47348aa3199a03d41d98ded01ba2ebc2368e331012272457b801b068e210c21e401b955624243cc88471d6e1b041718ef3076e11d433f855b0149004e01682630fbe32b4143840b01a2033c2c9849901ee0ce458181710a82296c0098d4700362d5c551401b8042341c68d8979154a19345518a51199a0ecc5de8c330942127c6ea83db017603543738c7503e218946f68baf1a4a2e546ef84f512da276c4ea812f02563bcc75b8aa7137e15c411681f70de61c24112870f047200ec00d87c115ce251c17282e90112175c3f98509135a081c3978e691c7e0b820b8c171005a063c5ab8aa2831f341c01682630fbe035468d8d25154a102c07b851d06720344067849916063bcc7658cad0a82296c0098eb71866128424f8dd51a8e0f6c05d86e718ea07c452882870b262a9c01a8e6915462784666845d076616e46ef84ed09ea03d46f680dd05a638fc266417195522a8c4ee8a4b0daa2a9207ac1bb02e100d62b88593154e26fc47f87d7070e0e0c07a8919077a2f5c01a853705e6116402d87950cb21ba43cf418d8346014c0cb4185825a059c602410d825604b40868c0482e327741d38c0082b710c42c140f592c60fe206aca51188e30cc68780091545023e75f83ca806b2464457402d95422a9c01a802d09de18ec422802f155500b60168593154e2a844e88513011e2aac137858b0d2610ac31d8ab10f6e2a8a047c035108900b601a8aa1005a1d34047818c805b00d46ea8c330942341c24f80bb196e10e42178463154e2a844e885131a8e31d40f880d5155638a4253832d0f322424242808f0be20bf46f6871f1cd209dc71f86ed100e00b455080d515560cb45548035094e0bf455389090a26023c3aa875d13a21e6438f87db13520f6422589a5133e2c2c07a8347068a0d0c0ad852b0ebe0c145d385530bba0e1430f85ef116e23445378641154a)))) (q (q (ReplayFast.packedGroup 6 0x6c1a3832109362e5c3334027803a00b40098aa7004e00ac17e87d7006100ae009801d003200b4013802f00360d141a1842c804f006400e802d1546085c01384cb068a0d0c0194027805e38a46ea8c330942341c24f80bb005a03543738463188e294466684791546278420d81f10be22aac376801d00a605ac2fc88090056006422a8217002612bc1048eb71de6009c10b84c507be2fc2019c28102b1009e5538aab0b6a39a43608e291baa17e46ef89e10fb61bb46838347068a0d0c2618e3f027a015c4c1802715ee1be43c38e331c8e147456583291d7e0ac4195845b05560d52015c02d00262a9c0178aab00320074257820912121e644df801b068e0d141a18321093629bc5cb86fd136611642f082fb154604f402b803907021024015402f954600b400c801d095e12241ef83e117e10076009801d00762aaa013caa7155624243cc88430ece163c2b881f7083a26fc3ea8ba7158a18dc131818501d2104c17988b7093628bc51a8089138a2b9c0f681130d1218c416389810b0204a44918ab900e2172c0cb870d112d006e5538aab0f3226fc19a88c50936237400d8c56803b211400cc02d0026007455189e11552277455386e51bd626fc28e8ecb1baa30cc2508d07093e02ec013865500322aa43d789dd154e199c61887a507fa1e2c2a088a7095a12a42108055080a028402d839e80332aac71487990dda0cb43f089f3197239a400c84391a3a040c6878d2508c614f4400830f0be2202466681c9166a2acc05f8e3313922bdc24e881d0cd6311c52884c7058a1b845658c851dd60a441e58ebf07363ada013c01d1552277455389bf00262a940138013003a2aa455289dd14ce1ebc52c806b189a00b4553866717f204a40a481d51546229c213842107c62a9452c8aa90f5e2a9c333814313ba1f344df87770a02100c1b88931037a13e42b4883d00b6230461b81eb03c207a415f8bcd0e6a1ce403c402795561e644f98018803b375461984a11a0e127c05d801d0206118c55286551a3a14747658013005a2a9c0138aab1c521bb40178c4701aa29442da853d1a4a39a40f885f1154633344f0805308ba2e5437c8ddf0bf21e1c4048e330f2e27247798af70e32014424e8eb7197220745e08c971dd61b84047402f804e2aac3768aa7121238a46ea8c330942341c24f80bb003a040c2318aa50caa347428e8ecb002600b40178ef30cce37b455189e100a631d40f88baf0be233340bf8d0f1a4a2e542368ddf101237d40198059051e2a9c55589090f3226fc2ce8a850fae289c42e818103221a3409188cd0492210c1818553025204844ca88b7069211dc4598064806739a43cb8e3301ba31ac59a801f002a15e471f81c9048632e475b8513092e04442c78b6c80632f7c3ac8032805f007455286190059009e6ea8c330942341c24f80bb003a040c2318aa50caa347428e8ecb002600b455384990a8212b42548e3f154627840298c7503e200bc06a8a511a4a2e546ef84ed09ea013c6ea8c330942341c24f80bb003a040c231802d154a2a8c0298c7503e2195468e802f01aa34945ca8ddf09da13d44f083391c7e150425484ad0932004c17c814308a21c640b68eb7199a09c422e86f905520b9c0138dd50caa341c06a8d25172a377c3c3858f0a3a3b2c55388ff150a1f5c22b85b5123238ac47a8e3310ea391c03083111bda118440e803117823bac14883cb1d7e01741108227043e30b41b7405d95ce022416488cb1972086402e40278b5e068401380571606020402f8ae6809f3bcc3338ded199a11741d986f901ba0aa4173804f1cd20b8475b811104ea07bc1148c2d1c6a1e5c72986ed1c560af202fc1fd03f2066202ec33f06a500c623d814b18e500be00e802d154a2a8c4538013154e0a3c19d802f0a8212a42568c31114e126417c845100ba11dc02a402f80620e5c3eb802e8063037c4ca803100ee27aa02ec059051e0eac17c814308a205b42db81a508ee03645738085019212d406540538e022dfa00ec01d1556004c0168aa30076098c09f878c80772a9c01d87db087500766ea8013154e007417c86671bda341c016818d01aa30cc25080bb0dce2a8c4f080df199a117420d8baf093e118c0f884591de60bec17e8541067212643b3858f0a3a3b2c0178e6900ba07141018e3f00b6014c1838ae701fe235470080810c162d9c4ca884704320c1475b81d1089901765538013031a007417e82f9005e39a42b88dd518661284683849f017600b406a86e708c62a8c4f080df199a117420d81f1193e199c6f684591de6229c2a083390ece163c52889bf0a3a3b2c68d83b31c7e00ec71585f1027e19840758091106e043407a86af091e2acc045403b954e26fc0c7402f8b1e26fc47f8a8505b61a3433a845e803b01740098aa7003a199c779802d031a2a8c4f0854114b6229c19c8d0701aa29444df8ccd1c7e00bc71f8dd500262a9c00e86671bda341c016818d01aa30cc25080bb0dce2a8c4f08ccd08ba106c5d7849f08c607c402e8e691de6150419c84990ece163c5288c470076004c02e87670b1e016c1d680030be500ee01d81c5040611645738cb1011224945d885f3072614d4380834f06b232e40628e531c5605c422385f9100e1c8a01dc541154e1f6c3ea8ac5012215c452d876700de20dc3b3858f04c604fc0018419124a) (q (ReplayFast.packedGroup 6 0x13440d4847f16621e544a785c70a3e180c2c9890a809f126c5e4403f9552001c2928aab1212157c1e7874913ba1e0c268863310de210c1d087f70ba900e62928aab083a004c553829f013a018201bc58f1919003e71f824280132a8c55380130072003c0048aa90f9a277401f8521048a00da01fc00704c100f655189e118661284666817f18ca19ac22e403980122a9c5548667001f00245548013001e00e42928521154d00e601c8aa6801f003c0048aa915420cb45558aa7007e00e2007c00f15560ce40048aa900262a9c3e689bf00be00e40d38921126200f45518a4b00aa09dc02782f50fea25e42518c8280bf2a9c0048aa90f9a2a9402f8065001e2114555406583aa27744bc8aa312fe0e9c055405f80122aa455380398f9a0fda007c01300be2a9a004caa70012004c007829f0e92242401c8aa10a260a34030caa71542144c08089c704de0bba01cc061001e2a9c00480130072019419c834d021e0a7c3a489090abe0b6416b89b505850196484855f0e4a018e087829f0e9224242af82d905ae1c54161403980c60be401c4063853e12f431a810f10c60df45d084d5169227544ed87491212157c2c782d905ae233c3ba8c8d05e6179c2f687a709b5018655380090026003c14f8749154e1e6451d89090abe26fc087834104261d3c4318c8e801f2a9c0048013001e0424550400f801e0024553801300be14840a3825505022a8a02fc799147624242af89bf021e069c4a1898b0c7a32542878509062622d202ecaa700260424550405b8696173201cc14d086a018c2fa400f954a003c55380091212004c2af87d7119a164442e8521151a00e40c08afd0672125407488b311622314035400f954a00240098aa7001e016c29084670a4a00e65538799147624242af89bf0072250c46e863d01d22e9c45482350a1212f202dc2f90f3228ec55285930a420ce429285f3124e24941ab84830b1616342b88a5b166e26fc3d68bf4801f2a94551800f0b26004c0048aa71212043c02b87b704c600ca02bc14114d9003e6ea8d1b186612840098aa50dde002c5518ccd02fe13743458463154e002444e8aa113c232e40e48c65063e07c4484879900723bcc3768521001e1e6451d89090abe0a7c0d780e91152050425e400f9a8e04fc54e85cd1bbe313c27682a909ea015c19c88c5092a0d5c1ad8c39124e0ab4089800f0ebd015e765851d1c7e39a41218eb7028e102a01ccaa70a1e05bc13f4027891a12a424140098012009c55180551556149419c84cb00262a9c4df81a7005e23fc281804f05ae001c17980ff0c6a075a017c3390a4a2a8c02a802f00262a9c19c82f90b5e2a8c0aa80550a4a015c05a8039000609e202bcaa302aa0a0414284cb137e069c507804f05ae001c12d887d05e60f4407f826b04be170c2a48635042612a43c7823d05de015c636402f80262a9c4df81a7154200cc01a87570c8a062c2298549125e1e44017842a80ab164c2c78970809f25c452680cf01a209dc581887f0e9500ce5508aa7006600d2026c8b50ede2a2a013c009155600fc5528aa300122aac0138030807f2a9c0098aa1006a0ce4019818b115500ee2c78007180900e619c82f90b5e24440c5868308a612340ad4031876e229a013caab00262a9c4df8026805f1544641402b974e1544293400995462a9c009802f006a0024015856680132a8c0158aab1a8e375468d8c330942004c55286ef00160f6c553802f006a3bcc715803113c204fc6238a51001213743458c7503e217c401c8845155500e6765851d00f2067c6f68ccd1cd211746328a9d0bf200e40a3840a80733adc71f80a4806b1fec550403185121734066813f04a61c2a017caa3005600bc1408157154e26fc55580130672095c5b082770b26051c018802b02ae00bc1408cac80632a840808645006600fc0268911121e241450f87a313b627b45e680890ab205444ba812707a100be0158d471baa346c61984a100262a94377800b07b6055c7798e2b15562a9c52883390b9a311c00484dd0d1631d40f885f1199a11740178323153a377c2fc801900722aac715802b1a8e375468d8c330942004c55286ef00160f6c5288157154e1734623800909ba1a2c63a81f10be2333422e8323153a17e400c8ddf005e29642b889bf1de627840188aa514b2311c68d8d471c562aac61982770cf2094412b8cb9028e0a1c3568eb70fd21e1c3268e33006a006c07b40318816164c0a38eb7034e00c44df81a713c20ce45528d1b02ae351c6278cb90c8a144c33b84e1007e079424c8cad143e171c1438bcd0a8e1fa436e879b071100c63c38e33003611841718af71cd223fc3eb8503077621fc3d188b505e628c451b803106d500e65508cb702021d5c32283dd1cd200cc05a8593028e00fc75b85870d8237b41718df515ee04ec719801a80672a9c2898527045e154421540318d963232017c845155500b604a80e50efd00ae5558aa70672004c0178aa3005a00aa017c7491542040427785130cde271c36d8003135a1f5453680b50bad00b609f82630f1900ae0098aa515562a9c38989bf1546009e34e84990672163c2b882d7027e000c2418887016a296c58e8a0f12561b5c36983d1032500763fe8eb680371e0418840199c7e0b9a009c02f154e009c5548aab002600643e689090f32007425789bf0412) (ReplayFast.packedGroup 6 0x2dec014402b80162a9c009852106720024007800309962a9c3a48aa3137e0b5c29083390b1e069c01d85c705e60bac5e685030b3202242a88911121e241401a80b4804b26fc0d34003954a003c005800900262a9c5398a7d134a266c0018aa900560094422402b805626944c88aa50d3a2a9c39880570f1e01b423f402b83aa1ebc551852f000e02646494025802614845534003801e0be400489910016004c3a48aa70b1e0b5c00185010b32069c179400f8026002c553804d1546002c00180130062002c004800f067200cc08d8aa705ae00f459084a9095a2f141eb8a850e9202d4493859905e600ac0168aa7061a1e9c0038a5b14fa29cc3558733027e0a0446a819b0c1a0094058404d95521f344ee82d7015500b61d5828f00b200b4593402b8e922a9c2cc8aa1020200ac1e0404b841a083c09f819a807b002c39f800880672a9c005803d00260024005800f0062163c553833914fa29cc542804b0026002400580310b1e0ce43298aa714fa29cc5a6874905ae00cc00180b4809726fc0d3874905ae171c1798bcd141e02242a88911120a02d401a8aa2807b199c5544035937e069c389800701fe00d460287630b4a084c0a8878f127d00d61478adf018e029c06f4033954e26fc2cc8a1105e621244cb82af1302261431e811d191900c60058009002600c4005873f001100c65538a7314fa2aac2af89090e92308407487750b8e0c343a28bc90f4e1e4c0128a39109e1ed2007c00b001e012c004873f00262d343a48aa700622f1424a833907920f5c09c8a5b1546001c01e80b5154e2a9434e87331546001c07f873f150a1d241d684190be6265418180330e6629f45398aa50d3a2a9c35e8571061a0bbc2aa8789137100c6004800b0e661cfc0078aa700262aac48487750e92157c6108031093628cc01a4049955603a4484855f116e0bcc027824a807b0f2455487cd0ac627743d78230806b2a9c55589090026002c3a4855f18421dd45418aa50d3a002453e8a7305ae171c64687931372265c45b8865118a0732018caab1212157c552869d006224ac17981e903961e8437b834705bd00c655589090abe12cc5b58bc8801f003c55389bf0012002c39f873300262a9434e8749093628ec55583390272114c52d81a701d600ca007caa70026002c004873f00620ce45528003001d00ce2cc8bfe801f2a9c4df8a7d14e60b5c2b88033122202d45998aa90172003a019caa705ae00c44df87490b3228441798849083213c44c08985124a0c92018c7491556157c4848c570eea0a8c61084fa8053077447182f2801f2a9c42482f30f2a025a005c00f00262a9c0058009134e00d200dc99b0099003e0058031154e1484009400b954e004c00d800b006a016c551400b8036004c553800b11fe00ca005caa700362a8400981091556271c0058009067224840078495028e2f1459088c50ac6296c4cc834b12ce2a8c3c5824f154a242c14385710a3e2a9c550810900660fcc60089110aee0d94381860900521622007c00b12422a9c00d8aa10026042455583391cd238ac6a38dd51866128465b843909ba0b041ed8c47038e1b9c63a81f10be229444e387cd0a26073c3ab8ef300123adc01a8033154633344cc834b108a3b2c3d7851d0b7a00f428e8ecb154e243c49087cd0ae2075402a809b023e164c3bd80b5061e003a01ecaa51a3a2e1c10a8e3f0b2617e402f82431072147c3bd401b8036033412a82891545006e551803d00362a9c00589dd0d2205144df87cd14b215c460583a700a900f62b38aa480372a9c00988450a41002e551801b154e002c55089c70a26004c3ab8101155201745558339007a2f140a38b2107aa259c05a881114b608dc181863f174e3304293826d052e12ec27e81d8807b2a9c009800b00362aa402e8aab1c7e38ac6a38dd51866128465b843909ba0b041ed8aa11bda3bcc75b803500ca33340ab88ff009217347348ecb188e147452880fb0dce31d40f88baf0be2020c1da87c70f56278c34a803c80372a8c0058aa71552018419c801b028e02d4032c0330025006e6a38dd5186612840058cb70872137416083db002610cc63a81f11552017471585f100c2346c5528aa11bda3bcc5538eb7006a33340ab85cd188e294401980fb11fe2a747348ddf0bf237d400c813b0d8238cc00d8af7108a0b8a030c00b00262a9c55081091555002e0048013154e002c4778445030e019403081470a862a8a030c06500262a9c004800b137e23fc47988f111c6018455189bf034e23bc0c38339088a29ec53888f311fe2e1c525837f04ee21fc45a83d105e62d1c5168a310426054452d80890bae32343fb81fb04220b42032c013154e002400588ef030e11140328147081501960098aa5154e002400589bf11fe23cc47888e314f629c403081a7125629642b8869f0e0e142413f87170b8e18244f6864d059e2a2a005c00b0ace2a8a01ec21916ca108a005c065154604fc00581470815002e551813f0b9a2a946ea8ef300c23b2c28e8d1b00261bbc4f08ccd1bda351c01e8a9d1bbe37d45548c330942002c1ed817f09ba34942728ca303e213b4223806b1cd23adc71f80a480d7346c5528aa70a0e0aa47158c4f021232e2032caa70a42004a030c013108a0182024c04901c6150a030c521154d017e41d84d10b8e272a02ac921154e))) (q (q (ReplayFast.packedGroup 6 0x285a015c767154e26fc11a8901006e24b455483730c6e1a345d4894f0e7e204c30e4029892e211c014864a8047284c163861505e5007e001897b1545004600280030002070c1328aab0672126429d839d010e148c00f811306c21e6c56380e105e200cc571804300462a9c55084ef079a25ec03981610696058c27381170ba60454575802b005a0bf43eb80108067000c00082651556148c0e1849906720e740438361158e007c07082f101da184401a80ad00722a8c0198138807709a45504039800600045558339003e14ec1f880ad00ea0e7424c81c3000a030c0178377071e04e459180f907ce0a541dc83e8806b2aac0e188a68067000c00081c304ca1bc4061802f12f626345528b2503fe06540ae401d87d614c44a1400d954a2964271840e800f059c0b788d4800b00140038aa90a3e04b40958921001a0554551400d80060994061802f079a20c43244007805e0014305800301860be4551897b036e2a94237898d06ee19c4555800710d500160018265018600bc551897b036e05542c78aa510620014555801d000a2aac55182f9001a2aa200ec033068e001c550874d00a22aa449085650c5a30a433782f30b8a270411b4007800606dc552897b068e15d413280c303862cac5538501006a2aa4028882b126e130c1828857020a001c0c1801c80672aac001897b006a2aa40288aa10186307c017826502aa20c40db8aa50b1e070c595828b04f62a9c4df80330b6a2a9a019c6710732249423783ad0b8a1b8c019815f0e5a29640d58cb0806b000c0db8b8b1549003600181b717162a92002c003000200bc06182651546055441881b7154a25ec2c781c316560a2c13d853b00720be45548aa70aca00ec3cd8401006a000c00081b7154a00bc4bd858f018609940aa883105f22aa42b28921154e0bfc17e852303861bc41ce853b09320ce411987bd01de00342b980670086046431485fb104e00142e482f30436193440788130df6113a01acaa1006a274415b82f280772a9c17c8aa905fe0bf4001800104ca148c04381c30de20e7429d84990672030c01781b909020d9c4848799094e2a84078816d04661ef4006804302e6059437582f101522d5401d40398006000429d8113154625ec01e8aa7000600040e18861005e030c1328aa302aa20c40db8aa512f6163c19c8a19124a281429d811307a226fc01c403d95421d34553866f0bd100ee232836880731a244a3879b003d00d6098813305fa05e4553402f800603340008265038600bc01a8aab003e126429d839d010e1e6c1b08113158e03840738aa1154e27042788aeb09de11fc2e983cd069619f201ac035005e0334551897b0cd62a844e0866f154e13c44d68035005e033455384f115460a24580814f0cd62a844bd8a850cce2aa41118bdf035a2654181807f01662a9411d831c806f23e41114035816e2a8a019c3d908a60ae4249821c805f0d0c1a2802f02ba2a8a018caab03a6024c46989a30f66126c27b402f819a2c041448aa2805b070453f82ec80572aac15985a0803b01145508273003a2d42006c265001a01ec03f857301b5007e555839d0371007657c817680030004551401b826e001a00ac01f002a301a00cce6915ee127419b801908b6096400d8c85064e007476540259d6e0304360802480530fd41ff8452804b260c57b8eb70a3a0092013c29d0979009640e838c80230034008402195461124057401b9dd60ec200ccef30561004e5b38806801f2b1433d400b94fa247c1d440038006070c5564009954218ec27740078d1e2a9a001caad0012002c542800f0006004c0058aa7000e04cc5e280631555001e005800f079e2a9c0098aa30792001c07f83d707aa000c3a485210cce0ce4554834d004a00f40138013154e00240058003001e0f3c1e48a7314fa2a8c00380ff0a420ce41a680250cce2aa401e8029146225e435d8e2b164237b42bd89e10c6a3bcc61984a1199a05fc26e82c100421d246ea845d18ca1b9c23180191546079c02540199a3a1d8400d81f1175e377c36884471bea00640158e690e92154401b881b13aa31ac4b78e330f2e395435388ad113d00ae5d380f30dba3232014c979137e190c31a8749129a1e3c5d082ef0aa21b7c3f9871d01e63232013c7770059009631a8aa50d3a155a007c00b00122a14007401b954630cc2508ccd02fe11745288c47064634940298b94801f2a9c0098521114e2a9c00985210672000c321800f07b225e45a58a2d14b6009455380130006003c1ec80090a420ce4097812b003619340178aa4804b1e2c554400f8016163c55389bf0016002453e8a7300062a8c00985210672190c097812b0e9225e431a88b5128e28c4329878f000e03fc17785510fe603cc646400395462a9c004800b001e000c012801308e20f3c2928aab05aa269401f4025954a2a9c00580130006003c2928aab053e24242af83cf0e922a8c16a8aa9004a002c39f8008804b2a0c6108bcd0092078c0e587cd004a003c0018039001500960038a590f5e277434f84b7097a1fdc4214003954e004c290800b001e000c19c84cb004a2a8c0038260804b00ac0058aa70026148419c8009001e0be42c780030996009c3a48aa3091605a414784510526016423b8025053226fc1e1812900520f8c126899b12c900a655383ab17622f7461188f10d56) (ReplayFast.packedGroup 5 0x2a9c2da8e690f3237543768d0700fe03bc03e8667155237b41bb8223175e38a4018801310ce028c4c181ff10da19443b88893166a2acc4f28c5f1c8e2b2c00c400780222a9c4848006801b2a8c00181c304ca030c59284410886054c1ef8046801717e400a8866800f0034008800301860994551800b068a0d0c2218339000a007c017800914b2001a006c00301860994551800b068a0d0c2218005003e15c43b38aa714b208b435989bf0c6e01a411640078ae21d9c5538799137e043c43b800f0fb600342cf80070599003e55389bf0cc22a9c3cc89bf119a1e7c07489f9036a1eca005c005003e00440178009000600046838c47089202ec6668021085e0b046ea84631546070c13280c30036007c008857100122a9c3cc89bf000600040e1826509fe003c24b885900160fbc2cf86b3047d003e0048571003e003c359859f047e11ac0088aa70f3226fc001800103860994051801d0226076c4a3889514b6080c461895906a1007600180010386004400f8aa7054a00240178571001e1acc2cf823f08d61d9c3cc89bf04ca14ec0f6849b19162a0417e81890045006e5508cb904d227845878d1b166a177c21f81f100362a9c2da8e690f3226fc6ea86ed1c7e2e2c5548ded06ee2ebc714801d09362314765802510ce0054393401d8642194446e82fd01d2062401a4015802a2aca00dcaa110b20fb40208028801f2a9c4df80110f3213fc00f80090006070c152800b0936126418b8c8b0c762e9a005c22b001d0026004857100222dac42f8863068e2a9c3cc8005137e007c01785b51546000c0e180c30ece002c49289231176245445c81890b82237c17e82350f3e173c33f849b118a003c4fe85a30a1604d4330875b1542235412e82690ded00260088347003e2a9c00180010f3226fc55181c304ca030c5528269164a2a840a98029003613fc00484bc80371e644df803711062aa42a280268017007c0178767000a004442f886306fa0d1c5538799137e16d4551800304ca030c015801b07a600dc44183a307162aa417e800b0f52314c5d486a30c6e13244eb873f013e1804309861b0829006e00f802f0ece00445b5885f10c60d1c5538799137e000c0e18035003612f4007849b092e18dc24c802d0022218c25e8b6b10be2a9c3cc89bf1546000c33f8943003a077c019402d85e62a9c3cc89bf001e00b424d871f0b9e19fa00dc0fd003500d60b781670179003e0008483001a003c089820a8057007c01787670022217c4318347154e1e6400285b5000600040e182650186011401582fd0fb62e9c1c58ac51222035c08580a3125a00b409289ee806700ec299402d94b2)) (q (ReplayFast.packedGroup 2 0x1400f8aa70026000c061800104ca2a8c0038aa5005e070c0028011003e38fc0048d1d1a0e311c6668021120e09a45508b2502a6055c22480bb085e19546518cb7161e11042618dd50582118c0f8800f154e16d473486ed06ee38a40698ded175e00a40068ecb004a219c00b800a8027199c554400f8caa) (ReplayFast.packedGroup 0 0x155a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40080000000004000a000000004000000084010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40080000000004000a000000004000000084010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40080000000004000a000000004000000084010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 91, 122, 157, 159, 174, 215, 226, 229, 231, 235, 242] 0x408a40080000000004000a000000004000000084010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
