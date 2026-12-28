import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a66d4d8)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1508f0)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15269d28e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145683504)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x10aa13) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x185703604)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d239c64869)) (.fork (leaf 0x10f1a5) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846e8d1)) (.fork (leaf 0x110197) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f45682d) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x17a2d459895)) (.fork (leaf 0xc21742681d) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f879) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17aeee2a4)) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a6ad292)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1151dd)) (.fork (leaf 0x16a2644a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21d439865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd619431823) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63746d89b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2bf)) (leaf 0x1da374668cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15229c52889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x168eca29a)) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10c159) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 48 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1418d2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x176ee62a2)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1566a5290)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18c7112ae)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x109151) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1656c3298)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722844c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14267d4f8)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x180efa2a8)) (leaf 0x1a232462889)) (.fork (leaf 0xda1942682d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e6b5568)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1da2c45688d) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1468dc)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434831) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x16c6d129c)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc48831) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 41 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b66f4dc)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x173ee02a0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1546a128e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x85))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x146685508)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1021842e851) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14c868)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14167b4f4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e841) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17def42a6)) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15ceb2294)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1622b45282d) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14ce92522)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1d638c5586b)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14e86c)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x10114b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14227c4d897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e675282)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x152874)) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b435865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee39c53867)) (.fork (leaf 0x15629451883) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x149862)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x6604c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc5582b) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2b7)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d86a)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x106a0b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(start h 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x144681286)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1558fa)) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14b8e6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2944682d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15069928c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432863) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16f6d729e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e636c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0x122814))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 42 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 54 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13ae6e4da)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x172ede2a0)) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15369f28e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432863) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224446889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x145e84506)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1568fc)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1626bd296)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0x420740c815))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 55 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 42 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x140e7a284)) (leaf 0x17a2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1538f6)) (leaf 0x1111c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15b6af292)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a25449815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14c69128a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0x10716f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1696cb29a)) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822c4578a9) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 48 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13de74282)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1776e72a2)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1576a7290)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x5b036))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2b3)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x165ec4298)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(start h 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e4fa)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x181efc2a8)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a29451825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15eeb656a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f69752c)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14f8ee)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1d239462865)) (.fork (leaf 0x1be27c4d897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b454831) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13be704de)) (leaf 0x16a2cc51833)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43d875) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1518f2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1488e0)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x87))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1448d8)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c821) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1646c1580)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644a889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x141e7c4f6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043c841) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x154878)) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15deb4294)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x109147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x16b6cf29c)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1be2844f897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1e638c69873)) (.fork (leaf 0x1822c457831) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 49 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 53 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f677282)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x179eec2a4)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b435865) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1596ab292)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b432845) (leaf 0x73066))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e1dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2bb)) (leaf 0x1d636c6588b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1686c929a)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 57 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x144e82502)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d857) (leaf 0x1101f7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x184f02602)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x160eba572)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xb214424809) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14785e)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1706d929e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235469855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459893) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 60 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 50 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e280)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea35469855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1726dd2a0)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61b43582b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x152e9e28e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x145e84286)) (leaf 0x1722dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15687c)) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x161ebc576)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 55 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f861) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x153876)) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15aeae292)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda19422825) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xba56d236))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2b45582d) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14be9051e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63746d85b)) (.fork (leaf 0x10e18d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x63e)) (leaf 0x1ba3346584d)) (.fork (leaf 0x10416f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1622a453889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x168eca592)) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc56831) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(finish h)⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 52 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d673282)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x176ee65ca)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x156ea6290)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x5a034))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x18ff1862e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1656c3584)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 47 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e284)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1816fb2a8)) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x15eeb6294)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678af)) (.fork (leaf 0x1da2c45682d) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x16ced229c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17e27c4d897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c457831) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be70280)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ba35462895)) (.fork (leaf 0x104a07) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x151872)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x148860)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x144858)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842c851) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15787e)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239454869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14c8e8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33827) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c284)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e6f52a6)) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15d6b3564)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0x10c16f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14e8ec)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17e2844f89b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c457891) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13ee76282)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1528f4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1498e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x6a054))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1181ed)) (.fork (leaf 0x1d62ec558a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c619c32863) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2b9)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x167ec829a)) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(start h 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x144e82286)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xbe16c2b84f) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x184f022aa)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1606b9296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0x19222424809))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc33837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd219431845) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x16fed829e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235469895)) (.fork (leaf 0xf61cc3583b) (leaf 0x122894))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 50 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 54 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f280)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1736df2a0)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x153ea028e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xca18c22825) (leaf 0x5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x146685286)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842e859) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1887092ac)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1626bd578)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c31827) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 42 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14167b284)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17d6f32a6)) (leaf 0x1151c7)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14a8e4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11518d) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1696cb594)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 58 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13de744e6)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1776e75cc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14e29451883) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x157ea8290)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x5d03a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2b5)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x165ec4586)) (leaf 0x118a2f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 47 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1438d6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15587a)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14b866)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x14fe9828c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da374668c5)) (.fork (leaf 0xee1d439833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x16eed629e)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4b88f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b448831) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 54 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141852)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1766e55c8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x155ea4290)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x4e01c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x147e88288)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x10218428821) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18bf102ae)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x164ec2298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 56 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 47 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d284)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x20220438861) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1548f8)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15e6b5294)) (leaf 0x1161bd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2c45682d) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14685c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x110a1f))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722c454889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x16bed029c)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457891) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 49 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f6774ec)) (leaf 0x1722d459895)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043f87d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a6ed2a4)) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16629c51883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x159eac556)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432825) (leaf 0x79072))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec5582b) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14585a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2bd)) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1161a7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1686c9590)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x120890))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 48 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 52 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0x112a23))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1616bb296)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846f8d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2b44682d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1478de)) (leaf 0x1f22e45a839)) (.fork (leaf 0xda19431845) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3746688d)) (.fork (leaf 0xea1cc31833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x150870)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae5518aaf195500a60148c8e85d3251409342e78eae327216ac7d51a561f4a160cae115be049a15fcee11ded0af65588a8685771abc42b42b99436326a15bc223192d0ad627a8ca885672c846ad8b24856343fc0aa9100855f33a411142ad88ba1672155c93f15050aa682583c520990a9e86490cb16822d0c09542a5825623e450d42a186ae166214fc77d16ed0a6e35e8c90853340748194295a1160544846428ba2520a2a148c45d0b2909a61349134851709a4899426d84da326a13ccb2d165632aa13bc5a90b3909ce5918c9c83930724649827190c2216a137c5a90b2d09b61ca8cf7072d09ae3ee87e1195509a68968157225d099e3aa8c9c84cb1df45be42638f9a351c3e74261936e26e4655425f923a327212ec9a91aba269a112c225192d086e10d8c9a8443088464b425b98d225245ba425585960b14092407580ea1aa464d421785ae085a129c7530f9909460a3872f0f021c9a126c14703921d54393422b845633b4112424987860efc0944247914a229c65542439356356c4d7422f937626d409542199472086210eca8f151232aa10dc11b142e086651e812a842f0b3c09242118fae350c3e8420f8b96164a106c59304170dc41b781248237326c509811b142d08266478425040701c40674201991e109403a80ce83ff0d941b1812483fb0ccc19c812883f7454c8b1418b83163e4a0fbc18b1f2107d60c58f8e83e7062c7c641f183163e2a0adc15b1d4d07be0ad8ea483db056c75141eb82b63a820f4c15b1d3d05860b08e9883cf058474b41e582c23a520f1c1611d2507860b08e9082f705ec73d41df82f639e20eec17b1ced076e0bd8e7483b305ec73941d7834e388a0eac1a71c41074e0d38e1e83a3069c70e41cf82fa38020c2c1851be107360c28dee830f061c6f141b5830e37820b9cdd3036a05cc6e241cb836a37020dfc91b163906e63a687d4836f1c343878caa83673e9448e8fa683173e1c0008f888307217c430886310ca04ac4e989d5195506065d58b2682f739bc0a38e7082c33a34747875882bf39f46698e7e82bb3aa40a08eaa82b73a6c0a78e9c8017002c7258e5a801706dc0af81a71c4a069470b818b1c0e06146fb818302ba05840bd818102b6002c8b0915f1b0d002e0058d9482b7056c6d14181830236b20bdc17b1b7505860b08dca82bb05746ed4183830637a20afc1a7034a05f40c281871c6e38e47148e231c2638547058e031be2378c0d9817302be370c6e28dbf1b6602cc6d841b39ba606cc6e741b79c7639220dac1b51b5e04b46d841b582be36ca0d9c6f11921069e70c814d1c3506960be818b1c0905f60d281a702fa05cc0af8dd51bae373c6e18dc51b7e36cc0528db0834f061c6f241a5830a37ca0c5c18b030e060c6f3418b830a37d20c3cddd0006377a0c2cdeb025e37b20c1c15d02fa37620aec16102ba37220b0c17b02c236e20bdc18102f636aa0c0c1810306457c8ae8d848307002c6c9418182b636820bec15d02e6371a0aec16102ba36da0b0c17b02c236a20bdc17b02fa45748ad8d8282fb002c6c8417b82b6367a0b9c15d02be36d20aec16102ba369a0b0c16102e6456c8ac8d8082e7002c6c7416182b636720afc15d1b4a057c0b0915722aa35f20b0c00b1b15057e0ad8d9882bb05740af915922ae35fa0afc00b1b1905766cd815b9916365a005cc871b1100260048d27001505660048d250015055e0048d23001505560048d21001505460048d130015001e0048cf3001500160028cbb000d053e0028cb9000d05360028cb7000d000e0028cb5000d00060008cb30005051e0008cb1000504be0008caf000504b60008cad000504ae6468c89194d04a66458c871949049e6448c8d194504966438c8b1941048e5e5800a824324ec003411f926e001a08ec935000d046e4998006823324bc0034117925a001a08ac92b000d044e4948006822323a4001410f91ce000a086c8db0015042e3b9800682131dc400340fd8eda001a07cc767000d03de3b1800681eb1c8c00140f38e32000a078c6d5000d03be369800681db1b2400340eb8d8e001a074c6c5000d039e361800681c71a6400140db8d1a001a06cc68b000d0356344800681971a1c00340c98d0a001a063c681000d030633f8006817f19f400340bb8cf6001a05cc655000502d632680028167192c00140a58c92000a051c0070c8e0012050c0070c8a001204fc0070c86001204ec0070c82001204dc0070c7e001204cc0070c7a001204bc0030c76000204ac0030c720002049c0030c6e0002048c0030c6a0002047c0030c660002046c0030c620002045c0090c5e002a044c6190011021e30b8008810b176c004407d8ade002203dc56d001101e6227800880ef1124004406f85820012034c2bf0009019e15e800480cb0adc00240638562001202fc25f0011017612e800880b7096c00440598256001202bc12700090156091800480a70484002405181e60002027c0f100010136050800480970274002404981320012023c097000901160318000807b017c002403b80ba0012012c05b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3da40c541e39ece078a0edcf6503b507c67b081d0800f11b40f880071ebe0e747b74007800e3df2236cf4908d73ccc1bdcf1d06db3c1c1b2cef506c73b7c0f4cecb03c3057475c41d99cc6072a0aec35f02ba07a40f08e811cc207620aec15d1d590d7e72783479c5638f20dacdbf036907ee6de81b483af07ec0eb83652291075e0eb915083f707ec1a38365228d0d1e0eb914e85630ac487e836d21e50ac61589108868b0d1487d836d21e10d16158910683ef07dc1ba908883ef0a5484b41f583ea0dd484341f5852a42520f9c1f303ea06cc7d841f586f23efa0f9c3771f9907b60f681f303663eba0f9c3791f7907b61bb8fca83d707ac0f681b31f5907b61bc8fba83d70ddc7e441e583ca07ac0d98faa83d70de47dc41e586ee3f1a0c5c18b03ca0e747bb41e5800e3e120f1c1f703c60e747ba41e3800e3e0a0edc1f503b60e747b941db800e3e020e8c1f303a20e747b841d1800e3dfa0e6c1cd03da061c74281e4839b057475841cb839607ac0f181db1d05072e0ae8eae836b07441af8363039a06d40e5837a867b00e464742fda0e241bc17e906f084e41c217eca911935034642f886310ca21841a2890f025619b44d5833d068d033e64c8c8f006e034406782fd198a0c9a106cc9f0b960832234c001129e24544754467992e04fc1c1438d992e230c1c6435180020d42156cc9f0b520ab2137cc9f06ae16a41378ced0b3911861378c9e839306f40e4445b97022e745bb4181993a0a8c0c0424f870a093a1b9cc9f06e6083a22cc7e90352397c72e870b073e037c647445794fa34e45424227992e0adc66f822688ab324c41d8d311071114e64f859d19da165a228c59b193d113e2c98c9e889b167464f444b906e324a224c83519250e461c88c9a888f00044754445963e3272221cb271939055e0ab8c4688832c7464e443f964a32720acc1590c21034e0698c8e887b225464b4433829a1b5a218ca191935104e50a8c9a84eb000413a4411942e326a204c98f193110164c68c9881f7051c07d43938726326a1cac39519350e661cc8c9a880705442284401829e1dd21ffc12f00d503360668c8e81af035c64743fd819e323a1fdc0d1191d0bfe17f8c98804f04b401343f985fa3262161c005058505560aa857280c3000c03043f7828e1c9a182c30519310c061808c9887e7261464c43f1930e32621f7c15918ed0fb64c58c988013002463e43eb9066324a1f4c595193d0f9e1138c96845308a464b422b8456325a1f1c70119210f86097869e87bf1bec64843dd8e0632421edc899192d0f6637f8c9083bb224c64b41d3911e325a0c3c1dd03a6399c71d8c911c96394471f81871c4e1b8c71441d39c96074a16dc2db05c204921ebcedb0fc63b721e9c461024906e63ed81b881ef084407b87df02550f2e5238a4f19550eee01d8128875b2eb41d5cb791ac22dc21bdc37b1ba1074e0e98e5486d70dac89043a986d6447a1b1c3631bf90d7e1af8e0c874f2dc45ba82c112e2195a1d1c98919310cee7fc833b1ff50e8679788671e61019664c82ff00ca0c021cfc7f1036204ac0028128873b3db41c28f6a87373cf47978f3119dd0e5e7fc89bd1ff50c0e1818c98871f230c447438d8dc2223a1c5cbbb19390c1e64c8307197e0c0a1c4c551026a145a1c3c7810f12049a1c2c8d119210e0e64b8233056d088e64b823304460e060e381c502490dfe35d86fa86fb1d5c3e641d58f361e7409341cf88ba147c25741a7825a195a0d2c7950f1a049a0becc9912822e0c4c7417b992620ec69f883682c31d3c430885482bf278c4ef812682b70f041de8ca8816f29fc6b48a7a8017057c1be815b02c20614745817b03aa073c005817d034a069c7358e6d1c760dfc7138e5d1bf202dc647437f9c0238541bf8e291cbe382c3748c9086ff388c7088e211c6a39147258e56839f073c7188e3b1c85075671d81d51c8a39640058e6c86fb057475a415f9d8e3b141be815f1d6d0df60c28e8703ce07bc0efc15d1d6506160ef837d03a639640c281d51c8d0df673481d31c9639520e9c1851c76390a0c3c1731c5906160b981cf1c6505ce0e9837d06fe06140c3837b02e50dfe1b18dfe86fb0d7c707437b9b9a19e46e740079ef2001c7bd43799f6600147da43779f82257c7e14375992241f455d907e86db43a417790ea86d7327c88d85ab22310d968a181592289075e8a58009229907560e78e3503ae0d7c0d28e12839f07541b28363039d0d961af8e1086c737e46498dfb00ea323a0aecea902ba325c3cf8eaa836706cc64e43618eae22f442c435f9c120a6c705435d829a04a21a8c29d05b609d21a7c5ab0b390d2e4318861045d0d1e4e48caa868b269c4d8866d067a04ac4e08caa867b26fc19e43439072324a19fd0c909e2432a19ec9c502550cde5c28b76866b25045c18b7686630d2c197c9bd1931094e1298126865b1f4407b80db02550cae5088c9a865320c464940f78f9a03dc3e84327869a0d1c094431f91961d443e6431b96e6352c5bd43198b32327a18acad315aa049a0a0c1410f0e325a189c95112ae049a188c0a701560492187c47508e60492074cc910dfe03a437d430b9426326a17dcb8b171e0a2417f42f7a1922ccc86542f5949a294c09542f3950634ec54242f196e22b8c64e42ef8a662e3464c42ed826208aa137c35704dd)) (q (ReplayFast.packedGroup 6 0x327203ac0751925174616682d30249173e64b81390705173664b814b0b93091411445c78cd219640d345c59f9e3f622e1c8531a9e21422dfc801192516f643186af10a916ee2ff8c9e88e32e0c5bd400b8a9211c4005856d1d91002e0e6800a8b734264268909a8a9339f40828e7e8a6f2ecc87a41b5836a323a215c5370a92326a17ecc8f05fa10ac64c44eb89d6326a2dbc6db0d6a0f822cacab10b2916ce36f867109a500fe09e8598805300fc0148026883f107c2148ca880a3064c02845b18ade135c09445ad824e06942d5c6df0ce2069a08cc119087d167e20a840a8b3b02c40578a7c8b371b6c36f81268a8f326c2a38c988a37144c3ab851b0349094609382c10eaa09422ccc02b004d02ce05980a507bd165e1f180bf07bd16565d98677034a0cb22c9cb8b04c916465d98677134d01b603f806c82330464220458f8e121c1c655458d992e08cc09f8224893b40648189043093914ce64b82450a65162e3ed812a8b13434c85b90be8b0f23bc223458582ee13622c1cc9310c61a9c2bc45818b5e05622bed03f20a515e664984491a7a112a15dc22f06960aea2b9c6b510a105ce71d817283f701cc25c41b583f600e40da45718262159a2b7cc9b00e60f0c136456d9db6066c76e4569a0960f548264567825212e401884d88acb1d3421f81090fa9158e85690be81830df43ab80c08ac33c14786455d923a0ee22acc02b09b1039e073885a85eb412c17a904c81cf03b407384108aaf23cc223455585be0b640924553992e08cc09882248a973b6c3f48edc8a933e541478f96885741bc21590708a6f3e541468f968a271d5c5d6837d018303043ea449d893a0db424f9067094607d4289434390be14da086c10d0685151e47c8409023e0ae22a2c6771921137e43084de82fb326447f817c8a8319cc121453f986e327229dc07507f90936395824c8a73397c72e80df01ca04a229bc86519550ffe821905680db01b41ff453382960882291c0430265146e35c88508a2b2eb41be45138956428c2818511a15e143e86090d08a1b246c5d589b08a070de41ba8269073a077c14581ee8a0306f40858d35039113fe431812a89fb0b7c16c838089eb2e2c3be8bad16e913c63bb877b024d0e8e1d18d5707d913be64b822119ba0f9a276c65b034d042e3a5886110b103e608580f910b10a9664c8b8311fe032e1f880cb0811086e64d821b04321a9c15244eb843204ac47c843089d314841c444e78a76145a272c799070508c664b8231048208aa0e4c74b039102b660b85b1193502a605480ad02490e2e1c58551134d138e64c8525006e0bfa270c12709aa069a26fc74f10b106860de81a089bb2dfc5bd44db913e1de444d44d982ce33440b644d799360a1c1df8398884f08bc435842689ab1e3c3c58126827704ec09242b385663272196c9a71356045419642a384ea0d4415189a689a719740d344d195c63272182c79117662dc2180c30119ea0c12267c38b0aa21332138c74f04e11336095822f121e26c2265ca8b152609e2264c89f0f0a226a263c6af10c6131642d8d4510ad130e4798468897f2b3425f41a1815e11b20cec19d03420922260cb2f166204aa25fc8f708d10f4e22f83d2897b326c0cb84b900e609b20e1c27d04e904ce01580ad0266009a028c10302d5013e028804f089d07060e181c1024912ee1408274832f064c0cb8248826f04c409b81d2887b08cc11e843c82c7058c66d81648973064c0cb8128896b3264144853105fd11b61228233026208b201ac035032e05a2235c6d907c110ae2158a991935109e1308869045d0e7e4ae8a7a86f70dec548842719350dee54a8c9886ef2a445468c99191e149401b8300851b0a344808c9886db415c82c82a9207e408481540d7991e035c66383fa86d73f547f443659faa3fba0f8c1f106ed0d8e79a8f4a86bf3cd47a8434783c23c7a12ccf091e3d07967848f2483b3076477b415d82ba3b4a0e8cebb1da506ce75d8ecc800f06cc0e881e5000e3e720d9c1b31fad074612c81d108da3d8a12cc25908d63d3212cc1e906f63cda0f4c1e106da3c820f0c1e106ca3c2a0f0c1d906c63be20ecc1bb03d23b8a0ddc15d03c23b3a0aec1d902ba3af2035c12f014e01c40dd806a84af1fa40d4839e8397096412b417382e639440e5835f1cc907660b981d9068e394a158c2b106d50ea615883a886f30de41d444b3a18a435a256d0c721a912ae86290d4894f429485a44a3a14a42ca24fd06b03ed1276824905c8937411c82e4499a092416a24ad04720b5124680e9034891f3fd4805448b9fee402a244cff7201912160f98fe083173d5c0c544839eb2062a23ecf2d1e8111de7958f4088eb3cb47a144739dfe3c52005c00b1ddd11c60058eec82e711c40b98e2e88e338ac72041d7a272075a0f7d13703ad079e89c913e83bf44dc89f4185830a3b5a0e6c1851da9002e0c2800b1db1061e0e68ebe830b11c40ef81ef03ce061c0c28e8888e30734761446f839a3b020ebd13b03ad09a6895826886d7445c1b543a9a22a0daa1ced11107510ac687382b086f343941584345a1c60d121bad0e1068907de83d81f683eb41e40fa4295a0ee0a541ba9084852b0a5484941f39f4607ca0f6cfa103d907ae7cf81ea86ef3e6c0f241b3800e0ddc1bc8f9903663ea21bcc3791f6d0dde1bb8fc48317) (ReplayFast.packedGroup 6 0x172c15046bf951a1af60af84568d732ac44d946b78cb23fc2358cd190631104e64e8757175a0462195cc9b065635a420946ad99362a3415c42f38b7e0bca2d9c94b0b651aae35d8a348d532de46b38b76882f1e6c1fb440d881a105a2dcc02b0b7112761e78a4d09391a9601c803708090c9e7fc83271ff51a860ed8f391e9d1a7e08085d08d3b166c31744af820212ba025c39100960e6234dc7e90f9d076e21581da836b10ac0da41e38856078a241c42b0905062e215818a893b1274094439597562dea141c3d30a3e145a0fdc399072a0a0c0fd469995620cb234bc5a702b114ce64b85fb0a651a5646587570d5e170a30acbb30c29011e1dc8047075d1a4e121866f0999175601b85d48127025c04986770cb918fe56a863e8b9b2ac43708a8d14fd158679e839b07421582299cc970b9a332c29946919ff227347fd468f993a11046b984448d1b232c3ab885c8bdb43248658b430bd91a2e08284ae85572a3415541cf86f62a342714057839e147c02b84b68d1319c40d142ab95520aaa343cb7f17422df2342c73710c21f6c20045ff885a17fa341c75507ed10ae7ae823d1eb5061621581850d023b420c2c1851dd11a0676d8edd19ce3b221add011201e0d6c4f28c9a8bdb43242f690ca81eb1c2c388812a81c7038c07a8126881f102c20d840f195119fe6b38a808407323c09280a9040519f64a48ac9175a2e0c5be467b8db21b74093466783320654654466596f635245b846038c06052c11646638702184c07d46619d6e07447728ee70ada3b240d942af992e0abc11240099862002232fc8f302be111a32ec1a50f99129e33b81a289472eb42c5877d0fb111f664e8757175a110220bc4171951068e465837c833f067c0d1824888eb11f423a8f2f1e623c9c6778f18861f17ec187844e88df184c2d48452884f131c121822f084e1d3c42c8b09160e0972147c46f051d07de0fb828e83d707dc25141db83b607aa0e6c1cd1dd110ae0c28eea851f0a3c25341f3851e42c20f6c1ed085607cc7f1465b83da3f7a32cc1ed1fb907d683481f4847b08f46474641862a190232bc091011a257430b465585b604941e984ba8acb159464e45018b7e14020dfc1bf193916ce3bd85b28aaf24f42ab44e58f2213920d0c5fd034111ae40286a308d5130e4ef84c284ef327c57182768c6f025c31b45ed89f217b222fc45f06aa0a041a842298452325a208c411193500fe055803e87470e8c64c43018602326225fc9df097d07460f881d08ca70e1445f822a8ca325744ad81268c9f23fc5c183f08a5b14b42938ca88c9b01ec65442f3993e17ec1f440b195060bcc11280b1191d192e83381f48c9319dc3e6464789a20fa2322c1490087010c01346438a6a0562320c127034a1d443fd863f8e660fda31ec11902550fbe60983ee8c7730d464e46398c6e049a309c46308ca04921f5cc930c260faa31bc093011e1fec1284635862a0c6a319c46f094518ae7e88fd885ef0bdc64e46298c5218ac65445db8376076415f856d1d910a5682985db20ca0a522c5c7df0b1518c64098811024d18be4a98ab114f518b645f8c908c573fe41988ffa8c533fec7fc83490c4f0e5c64c46259ff234147fd42e992960ba2228cc9f07d234342284623956219dc4d546218dce1b9416046018c0231ac64b461f99222ac41ef461d8f362b845b8461b92820bbc5bd416d82da33040b540ad815a324a0dfcbab037d186609c813d0249185e5d68615834a2dc2309cd4f0651019e03381288c233c641d08f231e7114461ba828f0a21183e5588c908c1b324c43085788c1727ac4f7812682a7054c00682d7005a181a304c02d05fd0e6e79f839b1e323c8a114c2291996088225dc29d06aa12ea303c1250622009a15ad0c921960cfc15a45d79e5e175c79846058466059a2f6c4f7193a04a45a085ec8bff108465445f7851e42ba2fac283025117ce64d828707250ed61bd8a8d07290ece1da8cf907650e4e64d8399198e0e4a2aec9170ab901d603a8c8e8bdf14942f7400380060f3c09445ef806e05922f6c003025517a648b8446835706ac0d7815a8bc72eb42c9c9490b2517865c58b7c823f1b8c64840cb8812032c08f812a80930ff402483fa8b3f325c30180af0b19146628c84e6841f327c0de820e83630d4c057843b0b3d06a676d8edd035206c409445df82ca01540b343dd99220f6469983dc8bbb19dc1ec406f80de04a226dc8c309b5140e4a985028523327c2d482908b7304f40b245499c9605ca29bc67309a5140e55886e114f512760a7812a85fb14dc17e85b92012406c801849c893f14dc281446f85fa127a14ac2fd052907c62a4846e836b10ac0f840078a9210ac0da80071fdd07ae21581ea83db10ac0f64485885612120e6c5490399061e2a4818682bb06d42a4815c830b15240c243478a9206d41a341e98a9206d40f441d98a9206d40ec41bb8a9206d40dd41738a9206d40b941e18a9206d40f08f2488e7002c23943798a6e0de2158c53705610ea629b83a8868b14dc1a243758a6e0dd2253c5b9094d128e2dc84a283eb0bf40fa41f785fa41b40fb45db8b724282147c5b921450a36146828f193517660a2814902490e3e1c78c968baf21f443c812a8bab08cc09f81648aaf24542ab44118826355c20843d18cee2ee44d343c987920f4465445d3975a))) (q (q (ReplayFast.packedGroup 6 0x141427d85090a0e16fc2288c930c6e1ff403b82c116d22b7c33986df0d3a134c0d385a1081904766498583099e183426f86a3186e0474584870d0581047631b8c8f0a0a13ec284850700ee114422681c50869045e6488c97046608ac057811f0df101de4a98bc100ee0e1c261891519320c1c1ce85a10b4a047203bc9531782178464c83070b42169465480770692045a08ec3491951045e48a839c80b7016c4658c9080b7016c649811d193a1df428a81511921044e08b8113057106e6525815682a319c416086a30b6d047602d8c970a0a2f042c1811d1196324208ecc9d0eae1df40dc80c10faa04ac3ee87e1023230c461b8c1f043a047413785db0571016e3be8c9d191e142c28385bf04520e1428a805b19261ff433a82c080b71df45e0850b191e141c2df8229070a32743ab87d50fc21f7406081b90112094464b8c9f0a0a13ec2848593060e01ec64987fb0ffa19445be8b890f5a1e9c1f586a70256104c6188c1f08a2087413585a10b4a16740a8805b195109466488c8f193e2dac5b68b650e62313c62c842f192e142c283822919260a8c69884fb0a0a127c2a881c5193a14245e08ab10b6e0344225823d04a1127e64b850b0a0e08a40de8c93193a2f0464888cb093d0a8e64f8c970a16323c283842f0452324c0e28c59189e1cc45b58c9d0a0a14245e082a30aa2324455880d10af208cc35182508547325c398858318b2313c5b28b6d0a0a2f0415188cb19210a8e64e8757037203043ea812b0fba1f843994251845602ac188820b00020a8c3398250899f1544267866d048627341178306899f04ac267890f060e270c1ce442f8e622d945b58c97193e327464785050a12141c5e0842f015a1cd40c68c9108a22ac436181c5192634c42db843504a204b433982a307011cd621780ad070a1cc45b28b6d16d6325c64f8c9d0a0a141c5e08451037a324c6988c91093f145426386710b6e03dc2c38250885f022462c8c4f0e622d945b68b6b192e327c64e8c8f0a0a13ec284850717821cd429e8551031a09046488ab1093e07140fc8205192618dc06885790d460f9421a870b0d86166c03b8a830b4a10bc0ac449f992e1cd4648855115623274120853d01123164627873116ca2db45b58c9f191e141427d85090a0e2f042288c930c6e03442bc86a3093d1b0e0e2800109860e040a98c98886b0dbc105812d02a609442618c9887cb0da4385840f07ca10d43618ca88e6b0e1462c8c4f0e622d945b68c97193a14145e081b901821d5c3ea87dd0fc2160c0958733823230dc60f826f04d6087452282b9023b047408982728e63142c64785070b7e08a40448b6516da2dac64b8c9f193a141427d85091782324c3fd87fd08a21cc429e85510482127c648473199222db464e8bc1094d127e55885a50b4232a403b84c3122a326424f830680ef049c2cd867309a601dc0d3472d8ff61ff409342219932106417f405b8442016c15b47298eb2098a2c3c90b0b0d17864a085e087ef1d441fb40f7837204ac33580f68e4f319c45e889a867b0e141144077867a01da392c67302bd1c8e4a98ab1150506fe0df8c9c8c7f1e343a8863e8e430e0422743cf8ad204a417ad04b079e4132001d04b209a15a400182f48e3f1fa43f8812a8d97327426084430566243c3a7812a881b326420686ca837f30d40df470f8e1e04aa38ec4c702551c6e59c8b3f1955110664e8441024d0c7e33b831e8d2708bc34944eb90c62184275471990c2112236cc75712822ac4465867704ba131c1218915045e1974138c6b504e11b0e2d281588c9b2b7c26145db8242045c139439d935a34b44d84303938604aa0c0c25f193a09cc6a2818085170e74145407785fe0c0c03b864c893f0d244d8439b8b421694654435b8db21b0c2ed42fd86b60e6c17e442b8736127a003c6d90d8610ac003449186b6124214cc35b05310576361815c868f1b0c36c834683d31b0c36c81e883b31b0c36c81d883771b0c0dd41738d8605ca15fc6d9057d078636c86c303c111ce36c847280171b640058eff1e2d09a61cd826885170e6c145471786b6406238ac6d91df91c4e36c8efa8e230d6c80d470f921e133469689ac88830b043aa84408e1b19cc4d3444b82f6112a385cc9f0b4216d4226468b993e113467583e889ff230c338865c88ab218427f40fb820203ea225c44b08aa02b43454705956a1642381cc990832138a042cc9f0b42113404284b68e0300dc066432d8cee03a419646ff9562254c53f46fd8cd213b237dc25906bf0d7c0ed46ed806e1bb237ccab112a602da379ccff07f11bb608086eb8a620592374cb850d5113266488ab10bb9013645f87f9099100ee026803b00cd1b9e64c894906351a6607486988dcb326429883f88dc708cc17780510ae11b763128fe4873732748918c372249067e794839a833b06740cf815a8a7f14fc23e46d99de216fc77946d7993e0da42e586b1993e1ac422746d5804a04a2369c5f721811b464a78955024d1b3e64f845d0d9b327c2e584608d970cf417f4609884a182214fcb8b053d0d8e3c883ac82871094365413b828604ea1acc77d0d5106d61b181b481070a24366406b81060d6403546cd8b5212da365c03306111b2608181688d8f254c35c4447824e182c22346c58ca22dc22a4c5490d87389c08f8e288d8319dc55a89b28543) (ReplayFast.packedGroup 6 0x142c1168177048218140b5840f0072040416c81a7024a19a4036873b000a1b8a1cec67309da0e9c1ce870f1612137a27bc117178201743c883aa88d73274649805d1782045c1b18c9115be1d5c0a884ff0581103608b8333193a324c2068adf15c2327c2fe85bb0f220634648440d866616ec08b805d06c632720a8c6b508d5045e6478333193a324c5e08c97015e08cc08b8c9f0bfa05442df87fd0c5a13bc11382c10f320e1433a837c82a3324c64e8117192e0ccc64f85fd00ba323c4a48ae115be08cc0578bc102a2089c2a981f9192200e42b2859b05822ac433981dd16c6069a0a8cc9d19221d5c56f88cb0aca054432e4117991e0ccc64981170b7e103464b85fd193d103636b8c97015e16fc3168233044e13bc1c28799193a2f043ab87410a16170c20686af1921045e6478c97066602bc2d08117031e154a08bc333022e325c2d08c9f192e06f436b413389fa04cc3614117992201746498333192e16846478c9d193e25240578bc11196131c31e8117192e232c1c080010aca13dc2ca4117992e08cc09e802b022d18f664e87570c79045e26c8117044918f664e87410a162164431863c8e83325c11980af0c5a089c3cc80c08e7f23e44da84048c7b327426f863c8e7b09844d5473b898e137c09545a18bfa327a2c2cd3302c1142e61b850a83f304c40fc85848a17327c1b486b089ef13f436140bf81aa02fc3e7433380ba32741998c670b4218841b143338a16327c300805d193a324c1998c8f0e7632442b28c91192e04c411989491782063c0bf82290ad616fc00084d9007216ac2d682c10d0613dc354473b866632745e084a719211ce65c1873595921aa227bc10505de05aa20bceb7082d0d7686490cb054e13e427b835c8667327402e82a319260694351833319211cce1f884d88e63001407a456b992e08a411580ab0701142e02e8949151a115c64842c7993a2cbc487844280f7327c0de85fd0d61017602e807b058e319c4a98c93193a2f045b887f90c4222f40e9442f98ce0e3e4a9856a858f1e4402e4239832a08e2043c1f3218101ee64c8c8f006e327c02e8c9d178208cc1638369083210bc05783fb0a621b94033807b00f20b4c16683810d62021c3c88c6706d2254c5b886470b4a142c098838e858f017463385031921087621d82c704391be61a18aa701a1011e12f80468dd73fe44e38ffa80bb2f0402e8c8f1932325c1198037193a3244253813102fe1362150c1bd05411b0e0e381c50702184c36144d3826200dc11984d304510c0e7fc8ffb0d220c0a36cc1a507a324541e8405d9932324c64f8c9700ba06f40e287991922159464780370466136408b822b062200040d246c384160f22186c0010445033e86081f50bed017664f80cf0c021e6464b8c99191e00dc11983830452029c05584d90dda184c0bb820d00b9033e3cc8c9f192e033c2fe862d191d045e0bb805c819f324464c85310f32325c6498bc10aca323c01b82330bbe1b0c22b837b061a045c06746c392b60692067c0cf0c451a76119859c8c5f325c18883828c5b325c05783828c1b00ac64745e19fda157a2dbc62d023e02bc0e945a1951a252453e40938ea2024a03ecfe5072e01f22cec0370dd5105e15f835b08b23b6a1eacf5303c508861ea841680cf326401b8220807b00f403345839dca1c4a186c30d05fd15ae5ba8d7516e1159635183328abf400c38b4557806e1812287c14f01e90c3618683f88a17129c64843f1807200dc1f844d382ee059a199c7fd0b6d0b0e19982c2899f2ddc6a68b7a860f2504183449f866a432a24ec2bf1e1d11c615f8258886b412c8268569082d10be2fe8c9e882f294c24e4253834a094a17ed0030e2e40aa127c66b0f9d0226060840c80bb02245e0805c83973b6c76e81a9029a1c7a03ecfed05f9017603e805d0abe093c0e5856a83b73d3c0ed406f857e3c3c79140478772011c03741a38cf2068c64843af853a0eba1e4c29d04e901fe1e4807f076d104e5648470881b159431e43e5895617dc287842a866b13dc27c8128860f2b241838bab1a9a11c2183cbab0669016e02d830719220e6e63386e115620772183c30719210e3e2d0839b06a3199c11cc23902cd0c1e02d8c67191e14243818502857319cc0d342a395be155a128c72b0e92105a10ec369083202bc20541dd951a252454341cf9826303c655418d8cf60476461838f1aa2077202dcc8f0a12141c64b805b1922073c08e818f0aa50476057811f0e45016e02d8c9081cf218c073405b993e325c08e8c93037a07142df8509191e016c0e78233193a14142858bc111960634115821d12921b6412884fb0a161414283850909ce0224647823306d20d441c0802b0c0a01741f2425188ae2db428a86790b320e041058350843b14245e08703094e254c5b68456831b02bc08f8722823b142464781cf192e08cc2858507056e02bc08f8723192101de47985e880b7325c64f8c9d191e141c128805b00ee0474283854f0a7a02b464b850509f614240c68241192211440fc8205192618dc1f2869d15be1b0a08ec553022f02bc08f862f192101de64e8bc10efa129c648405b84a2327c647850b022e016c2a889530a9e14f41288c97193e327464784fb0a122f041c28245031a09046488ab1023a016c64b8c91193a09042a889530a9e14f41288c9f191e)) (q (ReplayFast.packedGroup 6 0xeac2db843d026e0bc420381d3058201440428b87025a1bf41ce85430ab610ec16c83810a1608b439d81890482001407d840f0ae2049418e807e817322fc4ef89e31ad2319c3708703129207541d58a7f080e0b045528b8716fe1bf464983430ff2226c44e8cab181e307c42c873b15fa06e202dc4fb0172327c22e811900b627943858c990a9e14f46708509191e138c01b8421085a0d4465440b9992602e408c855112822f0400d87f900b6327463389df13c629a453981d5192222fc381807d1136094426f889d1142057c60f86730e7902e64a08bc10036319c2e68c9080fb24fc3fc87408037327c64e80b9192e006c2fd85fd0d5a18044ef807d192e0464098853102fe155c647407d99320eac57089491922166c55880b68037323c02e8c9f13ca046464b81310036330c191803f0c060e0c11480a70312184c07d83c90c5d006e08c80b9193a017407e89e30036417c4a98c9713ae40dc8868549026206047a3856d1d6e07442c18f19030e06147898f270ac20f546498f031e1a18440ed865b001611d40f68fe51fe212246488ab1192e04c4119801921b2327439c8397200e124403e8c97026214c40bf855680fb171403e4181993214c40bf85568037254c6488c97026229cc538862d0aa62dc40fc82c100720ae200cc01b003103f608c818f0172327464f805d05c6326408c8c8f19221544558895309f6325c098823300a2142428289e5045215ac2c685bf04ea2d9412f829303020e2c30f80fd0ce61a0c0af42e38232323c6488ab112a6325c11984fb0a1214144f2813109a6175401b85bf03f204142b5858d04ea2d9412f86830e4a0e2a00ec2e505c5006600c801d0acd1b0e8038490868f06d41d08c9280bb016c02e41b799260d1c0db461f992e15c4648814d15621cc205cc0b90a0e277c4f181a48b3f0e5c7e841b7874206d205cc0b913c6277c0d240998cda06dc1ee407da14e42dc64e807d2192432c1ae8b4301321cc22a9cc97015e154a05cc0b900b9134e2698c968173046464b81310aa2016c27d8b6d16ae2dbc64e89df1ad2323c1198c91156216340bb855702d6326408280b9070a08cc0988c930e6628044ff87190c3d02e62df80b90c5a02da2c6c59f0b1a047c05b461f8d26131c6484603807e1b0a0e9ca7314e2074a060cc9d0eae030407cc85101f2216208cc119193a2ef42538c9085b30b641e4411982321e543c6815e8813326449f8999081103e607580f88a8b076c21fcf0d0c21046602d805c81f310fc08c80f9025510462a2861e881b1abc42d41e79922392c20641d783ce075a203c94918ce2dd2171c2e30e89101617184070702180a0c6c18d082204aa067c1eb207e12ac06740bb817610123a2cc97070218b21afc35f07411d0e33b80e8883700dc20d4741956222fc2638730857b1b8415e4731845e1334336824283eb414c0fa46999922230c55886988e4f196c7f8471b8c1209ba1bec8bd0f1e19c41be470398b62acc00440f19a6a216a076c0f101da214c42d86090b7e0c62307c11f0c1e2a0a26ac17f09aa0f6c0b341e583ca11aa1edc23d04660f6a0f7cc9905a21c0a0efc1df03dd0f6e64b87f9117a0f6a38bc61103b503d672f80f51cb91c560b981b28e2310cc07a83fa8d233fc42e4d0070e0910ae64b81310b910ff601b841907f9033e2159053019e43422ebc55f09ee1a441b585d70369141e283805c8cbf3f3c32f46ad8a0e0172331d04520ad197e1b283970abd0e9e47983a688632a343568d31086108ae30c822a83f7326c21281fa8027005c00986628907251404b865e84a32b84401825082a70044007815283db120c0f6418b831607b2242c483090909a60c5848483cf09a40f341df84d2077a248c71109211c4e38890308e0b1c4481741cd839a1c520c2c1850e29078e7aa81e28c7f3b9c3894609993a30da237c46f193d0c3e1878c9e8b5b19442d644118822326a0c6c18d1935047608e8c968bcb182464c456593c615920a8c5e502a1038e3fd863e817302e407146698f2219a2371ce5f1cba1cc429c46d78e36432a0dfcc9d0eaa06fa24fc49f21911a7e59c90ca8cff319c4a98b708cf73d140ed46758ff2226a334c8bd0ff2074a2d0ca8d155a16821f9c4051ac20fca330c7550ff62152323c5a908a118f64dd866f136517462d481ff0c8d0afe15f81e48b772ab42cd85a08b23254c2c8447d993a30d448b8adf08f9168633f8a828b23246c382457d986a1aec46587570b85143e2be81f482d305ac65e8168874700e41d1438d98ce0e3227fc6610e2513de8028716806b1a7c01a421d8bfa0872276c13d041912de11981390dd912c63c8872688d70e8479c441b88320c22033cc990a6208cc03386ed0ba1105e55885908127232c049440d857e105c76e43339cbe39742878538831b23e452686ac826712dc66884b080bb327c02e8c90822f13441b1405d822e319c0998c9d00ba045c206833319260da44a48bc10c3a0632208c6a714a610421d3c0ad0b520c2a0c6c79106c6134456f820f031904ce08b8c6702650e763398426826704cc64841518a5e169420d823b02b104ce2358c9d192601742068c8f06660da44a48bc1022e18743fc88bf02a2131c27b84d115be0b04385867b03aa04b409b81d3087a2dd42db839d05de04b41b489490876156c2a18cc30266) (q (ReplayFast.packedGroup 6 0x13fc09b8eb70216392c0b984ff001e16fc67681db071a3242085cec9036638ec0f3400f9c9605cc27f8c9103b6003c18285bf02160e340e382db09d1042e4a98c911c9605cc27f81db0dc204d44618c8f0b7e19dc5588791071a12c408a8bb3037a2274450862301b21d2c08587d90336048c2108c99193a107460f85048a133c0c1a841fb923607ea217c7570f22230c3248bad0cee1f640cd895318ce19fc30e8b7515be0bbc26c85570072326421785ad0a121ad42e28c9a8cf718241b045e59562245436889a68b6f1ad416043af824a082c1d744a79772129a24bc5490365123663386fe83831cfc64c400f801e005c0e0443f891a125c0b4438d8f220e32182c9530609076e64b8f470b6e076a08ac4171766045431141c1870219ec0e0843e8b033b442c1430588ba1794268830483c70f540f185b71e8904de6498f03026e076c2c081bd1e89179664b8f4703b616dc2a484fe88f711ec86442cf9936056c1c94275859e09d216bcc9905ae17921fdc9e506d2115a180c3fb00ca0c02215c1bd08550a4e1fd804905251aa65d9895316e9175e1b285d68167024464888cb0b5a2ab4059438f97660e3a342cf271e790bfe5c182fe8c3f1d2c34245e19fca0e5c2f045d78c3e175a155c11f13ae0aaa324cbb30c911a7e458889a899725242658a7e8983130408c46999292104a0e1c29d03851a464a087308b5704140b1455b8cda156a217c94b0b550bfe21782ef05fe3262347c12b08aa1acc42e42ff8de60bfa323c1d50c8d0bfe177842f05fd19d64a983048c8f2eac33f40df81be327c23184650622323a317c791175a2dc210fc6770d3108563238c9e81bf18bc64d821f042a327c2d48450819b037c03980cc896b32642128037096919a628f85510a2d18be3178c8e8cbf0b04341419383261362317c0af19220f66633895309a5069e4ae81a6832f326c2d485b0806304a425c80310c09036607483d901b204aa0b3c19702cd187e36e855e86ff157c1bf8ffa8c231bbc121460f8b360ba453f46038c26049410583c984fe0f221cec1050e5e1672075c85901d62142108c66b0fbe084219ec39d067a170a2eac6a7086501de56f80768ba7131c26f82bb0e1d173603e88bf09bd171e44f86210961010e055802d0085171646587570e36214208cc11919390eee5d5831316ed0c0602483bb060116de0de843f99263c0c21f4159846e05622c6c1310aad0b1e64e8bab058d08961c288bd04490b9e30482e70b8503ee0e280fa8b033c641d086fa8acf327c1c082908ac31b84648438985b60e222adc9bb04850f4e09283d301f505be0c9810302dd0c1663383048a9f325c30c838287bf32441c286bb07bd13865d58b7086ff157c2eb89c31ff102ce35d80b285671df41bf40bd817a030c1c842678c12099c15944058c121a3a0c7c5b5031d0b96081819302d100be01785de813f028404f80f5192109765808aff04b90b8e093867109c107360e68edb030a061c75b8ce51db907861718c9283b30b9420240b983b20782021c0110085014602880b88a7b117426885d3053d0d665d9835880ff01fc6474013801e004a0c4c18919210ff61fe8c8e8a5f23243814523815e183a1c6c38d192d120e3348c9680ef276403b406d86e2071c053806c843308ec10c40f181e2216216fc2df0a4506a60488482803f008c00f81a889bb2e7426e450982be0e6a283c4b902d110c62188c9a8a0b09841758242869f18241a744fb8cbe3262271c45d09d1135664d841500e20e42269c6e108d72ac405b443d9756188433f427d84fa2dd2217cb83006e3262210c5250aad00f6025803d0731107645f8bb50e0501ee64f836900f5102e1a187f909890fde4a9866486ff2b241bf41fb97721b0202bc28900ad065e0cb81fa875701c4092439d917e170a10cc4290431096e300825b04fb35dc5b9419184fa0e720c1c191139e060a1cec25507910e2e647842500910dfe5d686a886cf194435e42ed992e08cc176435f8ff60fda021c5d900850d467868f290ac108ae64b823304550c8e64782330e0105060a086e8863b0bbc5c5816a82cb041411e80390f6a05920f0c54903e23b442c18f0f03c211ac64942e383d20d7a16cc6d721910ae620e8c8e852713642ef86d484e709241c942418492065c36442198a5e16020c8c34313a2060a02cc6e10431014e02c80530321086645f8674809b1b8402641ed86ce0b62083c299092903fe2c587d8802703fc083801283cb2ac436880b683a71aec10c8911186a28d20dcc5c7024d063e2e08ca8831322fc1bf41818d3e43220bfc43b081504de7818f0d03ca324a087c601193d03f637086fe80a3044408784ce800b254c6478005193214c4649805101f9006e2688b70800b324c5e0801b193e03f40028601026e17f45398668826f2f0400d8005193e18042e68c908233110c6a2827281fb0014283405b8cb21a42002cbc10036016c00282ef0a6232643c884068173278c0ea8406810b221c4418b7080bb277c4f18c6703aa0bc2002cc8f1782006c02d805d000a277c4f181d5085d01fe01b841907f50016649805d00a201744eb8c91000a3272028c119193200dc5e0801b192222fc3fc89df13c6319c370813709a9001664f805d13ca016c4a48bc100361fe405c8151117e04644ef89e318ce1b843818a6903aa) (ReplayFast.packedGroup 6 0x136c1fe80350062327c64e842d00a2017464c85a90bfa254c1b48c6717561e44354843d05e2122c5c38b7f0c8e2194430886300c900d68118c9f0bfa254c119841502620aa475b818706d22eac7f2910d21b240dc2d48241006a00642b784d7060642dc7e78307072e16c424f84bd00561214853848f0026040c18e8299099e12542e8800f03c63f641d98fed2086157c022406585d610ba02ecc8f015e254c119841502622eac2ce86ed006e0804298828902de04141018c910526106c18083eb00d20e6c02e808280a332741e14045a06e40ac1b680ce8077006464c856905ea0f3c21a84b905ca26ec26c82ef074500c60188c9912a6326c64e8bab0ff2319c32c8c91117e14bc558839b045a01440488673170e109a018cc67085a327c2418c8f015e254c64e865904662eac2988131006e177c20c80490062324403f82cd19361fe45588285007608b42e68091161211ca01dc2330bbe01941fc806707ea011401d43eb9592305404283ea890732741e1442d993a10b463389531756108c332442d993e12d464e84d5193216a41ab84830262254c5d58c8f04660064648842d07b22ac42468731029e16c226ac4d50905090609882330481135664f8131191e08cc12083d9192112d664d83d91921120e64e83c398ce1e4421e848287673f943938508810302041e183b28857010c64d842506ae07841a9c013032d007e791842b003e1272193c7070ba905be119803702dd02a66478037083209fc08180a90601059e64d803702cd0c0e25e84d8806b326429882e519360a2425a841506a616c426a803480470a3435240218046008419340a18142028c18145098b92167c2a440c7855a2eac30485cc8177031c05d43659f9e13ec1b285348483326c1ab8425006e14c41c880190481078e26d850903c51036431840c87cb192c88683e4819b033464746698952167200fc01f0dc5197e64c8037084a0a2425a8cff0dc9175e33b8c908b8b06d42eb42e982be0ba223dc31d07e10dae1b5902a88f33b442e2404ba19211ec24f8479009517e635a84c4802f254c5d582f10d9900561ab801708c60052271c2dd0bf2138a32dc12500e3326c212807100c515267ec85488bcb2eac2f242bf893a0afa2a4c4ff0a9119665d5861c895f11942574399842e145a1c8cc9b051216a41cc406399360a242d48390807700ec03183b08b57324c60a817b0af216ac224430985120c2208ecc970dc204722dac52105c91236370841506f612322d1c5b50b46114a1ebc3fd1e0a0d421dbc45d07ad0ec61d88d0d076d193e09381d50d05189e7ed8364889f2794227400998b22ea400442cd859a323a193c3270c4d124636186430921191e34583e9089a16fc33d41e79d92079a2a4c5c90a92190e36e8fec824b010c09242e985d2161c093463f993e172c03d4623837a1b3a301c5fb08ba145a2f9c95d0cbe19422f2c3130cc907460e885830c7e1a0424b45dd992e1e4408e45c799261a841d045ab847a16aa2e2c56d0b0516165528a8b150d0f362b6847080ab108402a85ee878f12e41e383cd0ccd11ce04686d10e190f2e1e5858a843f3244370821e82e705cc2c1863f0d021c520f3c4cd1da218fc0f38eb70e290446239811083430d6c26d847507fa06820aec4cd02b9152680487048a6b40243894491a0121242281d0070e25048e32d812289ff196c7f944f78cb2048a0e6c1cd1e25002e0e6800a830b061478844db830a3c4a1adc185001509661ad825888570d6c78741d18a9207420b9c17303a102260448c9c806304c401844238ff2171a0c8c0970bc9005600a819087af0b2433441e184aa180a05cc0b903c10076681801c87932eac39a42e78856325a165c2c5079103ee23280fa80870b2c02142e38b960b9a09ac423026901de4a3807680270514009421f843e3242116c93f151a057c15e41f19766188a088c4750221076e11983d683430f540c5411183b6062a087c111090a043c75b8187030a3c0c78883510a9213fa088c10f1d6e061c0c2800b08ea3c0c788410f821e06142a481f0821f002c7818f1108ea09a42428f4506a2043c2a481f103ce324c1fe81a1193d043e7a28f4719260ff464f81bd0a9207c40f38c910ef2091437082330262037c116810f0bf6136c33a86a9100a200c4a9850302221f0c17144cd82e607c21fecf1907421a121aac6bb186a1a32026cc67009905be298816e83870d540e1420385a6080a1a3c5850ba50b3611983fc83d307a41a34203882a0b3401b820287e70fcc64c43d38dea1bc44d343bf99360efc2f9413b82760f4a139cc9b06ae09ca260c721193d122e3fc889d0d3d10b63fc88bf098d0dae2af84f70dba0daa11dc42d0476190a244cc910db61ad4208433795920cda223cc350d5510be1178243177219bc26644178eae327202eca6d00b90e564a9839487b7193c64c43d7827e0aba1c6c3810bf6119a182c953082d08d61c68c96822b254c08a41e79d920f5c2c041db86a20f520d9c4c119390246048808d0c8d04de48b8446826b08d42f385350d2d048e244848b0dba3fc2085c5dd1921003e6498e4b02e613fc64881db0dc2392c0b984ff1922076c2df800f037a0e32007ce4b02e613fc0ed800f0f22323c1ed810b1c9605cc27f8c8f03b6324418285bf042610bc64e410b98ce120a007ce4b02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x325c02089530066119423181ff0a7a3262020cc9d175600cc2688c9b06ae005c6488c9708ba16a42328463062201ec64c8071084a0a2430985d9072200b411883bd0782254c3328601022a32746488bab002e325c64d835700661194231807b193201c45588953018a11742688665189e03448118fd1021e3d1c16c8f03030a0ff41ea81e305320aa431b8613025a10941c883c500c240dc24a86011fca1adc016806300ea0a2418890d9216e16fc02090a7024a0bbc5a982fb07f20b4c82f80ff0c66307c6a280e12196012c58080c681c312ac0ae81df02720dd486886d30c960ffc2e486eb119619dc07041258066134422e8358822b08a415e824b046e0b3c29683f9066207c2070c26b0fb101ee019845d193a2eac2688941053d0186558863b0d76182c48d8a34808315e45d5817b15e608f408c8915028100ce00b8c97193600cc2e5826e8067005c64b807b0bce17c408a8c9b06ae16a40198017192e01ec2fd8c9d0efa0802019cc9900e210ac212828900820ce401982350722149c0ce82cf01c20182062c8cf1566002203dc0171936325c08a8c9d1922085413781c5038e020c64c830100f602ac32a812480f7005c64b8c9b042a071408a81c70106324464e826f19320c044a48b8b0b8216a407e835700f6005c0988c9680f708c409282db00f6195428c8645031e0b3c0ad841f007210e4146826d07da031414341259292232c14f85b30b6e0b8a04ac5bf193616a41ab86bb074a0e4c1408381025a049404a82c0824b252435d83a5012a04941c942f585ea326a180cbad19390bd619f85ed083e15ba145d037205601741454141970a2b245d583c902820e1c32985f8822b326c00b8c9704de182407fcc91022a32745d58c9101fe327434a8c9081ff232c3ab877d0cee03fa130cab11756254c068855b0d2209842e986af0c2210ca050ce4b01410bc62f385a706310bae33981a6826f275c2d04083838e071404140958db6025430585bb026e0ed216cce4b09990b5e2aa81b085a343641ba42cd92a613820dcc6370ca20e1c0dc41618e9e05842df833c858b047c2cd86530eaa170a15ecc97044e0fa405580a70c250ac664b85fd0c5908d611a8c98855b1b7c1cf4045868a0112045c08b086e103a128c2db09d1056636f8536808b056412840218abe0084022428f956a1b7c33983de8373166c0dc4145992e05140e2822884b72a3c45383ee84032e2c4a4825a80a31c9c7ec80511fda18cc2af84ab00ba080201ac503006a0e5c31542599c760962145d03f040f192c14a828f010e12ac10341c3a14e070a063c0c713610496146812483ff010c64d81ff0cb50a1e1a084028407057410142518272077a031cc9b084a018a11ac03306720fe2050c56d0141070e85681c2845b12541ff863307c9081e0ae90d10407080c0ef420182ba192c10081de84070dd409c42018a2204e20e1d0a7038616241ba813903be0ac40f9c4b3216d07be85681c283c73f94247859f09ed07660f984ac83ab07cc86141d18bee12b20e1c5f72185064682290588313410c24d400b801611da0b7c00b08e90576886837882b344341d44139a21a0a2a09bc07507c101f612a807c824b04dc093411d8582193a081c13102dd03f61ab85a2811f023c23940b3812a0642046c08d011e02ca03dc5eb00f501a60348c9681f70b140e140cf827203ea021c00d0085031e1a6832e81530c9c16c4065850e0192050c15d0b0501162af837f01420ccc02240918a620c22042cc991f9e024200bc01719222ab42eb8c910dc20622026cc9905120b5a00bc017009a117464f407d8386049203dc51d0b5e10a40ac404d809a021464f81bd002e17ec06f846d191d013603d804d192101ee64787f9002e021464f85fb029616d4290807b18ce323c4a98c9109a6005c29080850466052c0548017193e138c5588565117e02142b0852112a61fe40a58a8d057a277c03e87f9002e021464f85fb03b232741038bab0a16173203ec603193a07545e080cf083a226c245807d183e228412882610a8208b2054cc9903de1a7425b82d1015101ee64d824100f608541ab8c9900da32740e28c910712031a02dcfcf19323f941cb805a819f2f042a885cc81233f642f0408580d2324203fcc9f06ae0ab200bc01700fd020e02181e080ff0134648407b8466326c1ab85a9077e15c2034c79118ce0472033caa5151629fa02ed03700b900c625084810899005e64e80311922005c6478067193601ec32f4067806204c46478c910ff215940348c91191e00c42b2894900cd01a664c85310d3a1634082819b00d101ee4a48c67117e327c3c88bad00ce0bc435a82e304dd01a637088bf0f222eb43ab84b10be602143ec86710581019e6338131117e1e445d6875706c609f430e8adf05820bbc2d6867100721f640cd860480cb121c23f850680bb0db401a904280a340dc24d849520860aa48108548808b06ec1e640358a06190c29a403199221fe411a4017806200d464e80451922319c3c28c9f037a172c03d83d9002e326a022cc8f006a327c01885cb00f6319c0988c9d175606f41198019192201141ec80fd193609041bd86cd0b5232642d884d10c360b92022c36906ae0f6464d403598ce324437085dc806300c40268c908063014421680311e320e8475b818706b611dc64e8c8f03a2) (ReplayFast.packedGroup 6 0x166c6a28693098a0e7426c83d303362c04200409b813616a402d409ba04201940478c9d1922005c0018c9702622ac42ad8013015e0aac81b905f1e8e0b6475b8e4b02e6136c11982e707fa0f540d081e305320064081866906ba0f3c78190a71e1a1c5c1d9822d216d0256249869c811f02b464880170006325c0988ab1006e08cc173823105da0e0c329824b0b7e32745d584c70e622184385869d09b204140cc84490bfe14ea032cc91002e325c0988ab100262a3411982e708a211342df8609193a2eac062855b00c6174c35786a710c60e1445c86530cc2154c058811f02be19cc1ee824301de1c244b489b9039e0caa02dcc911562004c5468357002e325c11982e70262114422685bf0c1232745d580c50ab6018c2e983470d5e1a9c43185bd070a22e432986610aa602c408f86ff140627f40af8c4f011e098458281568027254c00b8c970006004c1208c988027004c00b8c9700b602ac053861280b7005c64b80bd002615ec2f385f100b6000c09882310136326c1ab823302620284167806508fe025205ec013002e325c05e80ab014e184a05ec0170006325c119805b002604c411882ed044e092c0e3857f0136326c1ab82190142184c167802b08fe121c0b1405b8026327400b8c9700062eac05e805b0156029c30940bd89a2326c1ab8233026218042fd857b0c3600641df82e504e604a404ac48700da16e4309405ba0463f941cb80171e8e0b640018eb71c9605cc64b82ed048a136c1fe83d5192232741258385026208c4558855b1756004c11982270b7e003c2bf84c70766026c34982a71f9e053c7ec9023002e3d1c16c80031d6e392c0b981a1091e0a6464d82a9093232741ab8c97046604c4648801908ba065c86c90b7082a417c07f403387e2058a009c017192e326c1378017192e326c07e8033000615d400980171e8e0b640018eb71c9605cc26d85cb07fa0f540d08033192e17f482f85fb21b2180485b8c9d19360aa48118233026232440f18ab117560a642ad8699214e0064120835d00b6126431984ab02ba075c09c837521a21b4c32583ff0afa40da009cc9719360d5c11981310032090405080130462065404a84d90502030c1a983108027326c1ab83bf026208cc00c85e70be20b3c20f815b05020c0c0cb826d0056004c1d540a18032326c1ab85430a52066417280a109b2065c139815500720dec146833107e5025600c8c9b06ae02f2019c017192e00cc00180d880fb2eac5588ac9018a1abc07483e3134a1c1c384844304f2313c2654033802e325c64d80fd20463d1c16c80031d6e392c0b984db04660b9c1fe83d50342089c007812305320aa40e38033038a01f47e7854909323f6427f82d720be327464885bf0262194c2638f0305da092c11890b706ae09bc12882f50c12436407090a7045a40dc04a8ae1037d03fe7f6855f2056198c063820681c32b2426f8fcf098e0e8478c90b717560aec16386cb01ea38ec33681bb079a1ae42e2891b051500ce0198017192e000c06cc0ab19360d5c1198131003216a410a8381050202f605e819304e500ce06c8017192e08cc1738227193a324409886531562156c01940d9802e325c1378c9a818f40fc2be90368153232c20840a1803210fc139409b99360d5c1198131026a059c17c852b059d01ee162859680c7156c1a3873080433f9400b8f47004100ce2df86091756174a001c953002e000c6488c9d0066325c0de853300f618042fe8bab1562199405b8ae100c501ee00b8003192e06f412282290292172c64b81bd048a051410586b0805b313c12d4003802e32740198c91192e00b4001814b0bf60edc03d8c9880c31aec61a816080832ab44eb81d28007327431b80331922005c64b80030c0217f42b280a08007005c64b802d00c2324464e803321b201ec64c80430aca01048538ab11756031c053811f03c2184c0098145042a11441c29021015a000c04d809d0cda06e406c89150d8d000e6488c9d006601ec64c8fd1021e005c7a382d91e0606141fe83d509ee0a6431b8565192e087408f81e5189e42dc82f8ab112a603145d580e113be2b7c48a84690b0e148c08c84551c762a245058a05088e40dc0018737166e2cf4123832880071154648812b00061abc05440e199223274019807b19323f4408780171e8e0b640c283fd07aa13dc14c8c97070a087482f8ab10aca18e4339828f1c7603a481b82a70006028c3a784a2818f005c64b802d00c208cc11340a18bca079436f82c08007005c7a382d9030a0ff41ea8c9100061b8c11680a10a8a1522030c033193a324400b8c97010601ec64c402d993a32444a98ab107a2005c64b806119223274019807b193217ec0a5863717561594063802d04520e14558859b037218e4339808f01d2243c095874f094500b60e281c7042e00b2063cab108ba2eac000836f04fe031c13a4061993a3244558895307a232746488ab1175600cc2b28639011e243c0dc806116122bec30f8c9d19221a5409540618aca0e1c03086370f860eea063c63904be023a016c1c7038a0e042ec812d005a049c3038679016501ee2b2864d12a60e1c0ac863880c72b7c2cd40618c6e18e42cd82ea8083254c5d584bf070e0cda019c0170066010464e8c9b06ae134464b85cb037a14cc64b8bab037a1ac430083f680972e141594041802e)) (q (ReplayFast.packedGroup 6 0x29c0f0401d9922005c0018c970262003c64c823305ce3d1c75b8e4b02e63c0c786871705b2136c1fe83d51fa23f6427f81a109ee124464e80c5006e14c411c801902060f3c25b80131fca2ac400e80af0156029c188811f20be082c13f80b70e160014627839900464364018800f002e325c0018c99096e0074055820b062209fc6488f4704660b9c75b8e4b02e63c0c786871705b2136c1fe83d51fa23f6427f81a109ee124464e8131018a2eac55880af0026047c05b8c4f01a200843858003002e325c1198131193200dc26c81990a6208e4009866908a2113411d85bf0b82063c2d585ff00ea0c8c03c83f88043429c29880a7000a0e6486c801900461c2c82f8fe51fda00dc26c81990472040c1e78f1900423f9464c80371fa217042bb90b70bfe08ec1fc818f0c520d242868050804309bc8108549093218cc71d80212056198c32581c3052a40fc2be9036806308a410a8451049640842d290b70c52152424c80fe803b005c001800f192e08cc0988c99006e13640bc82ec801f005c64b800f00262a344f28523002e000c64b8233001e04c41b7856b044600ac0bc84d8801f003c00b8003192e0074053803521b201947e780171e8e0b640018eb71c9605cc26d8c9704660b9c1fe83d51e063c3438b80310b5240842a48c91003a02bc009811f026200ec0d084f71fb213fc2488019001e32740628ab1151a1bfc62780230a46277c5d5856500722eac09b9037151a417c3048577216e08a41168385214e01f415280328073113c33b88cb0eae069408580e90fb2066c06a84d9007207042d6812b15c2093201acc97026214841288145019e04040b8816880672b243654031802e325c0018013001e01947e78f4704660b9c75b8e4b02e63c0c78687171fb20b6426d83fd07aa13fc0d084f70922007464880af023e32742b280a7015604c4228844d038a08141c0860904a2436414e8001216e031409b9037151a417c7e78fd909fe006401d8ab10dfe313c0188bab151a23fc5c183db0792102405a84408063429c011822d0a12408414084bb000a04cc192832100a60924054829b0761008e86490cb03020d7459f8098803b000c00b8c9702620e0c2df8c9104660b9c329800f05da327426381c5038e094486c8013151a092c1188f4705b23adc72581730342136c1fe83d500ca3f3c27b8f031e1a1c5c7ec84ff09221c2c00c862500762ac400e80ad0b4a16a42bb9021006217248538023151a275c0308077186a1aec03d821a804740dc85b8035045a417c27e82df0876103c1118529033207b4252816a803b019400b8c97000604c4009823300760e0c2df8c9105ce194c00782ed193a131c0e281c704a243645468565049608c47a382d91d6e392c0b981a109b60ff41ea8fcf09ee3c0c78687171fb213fc248870b0742113430490b709be08bc0be90a7003a2eac78c8e4b0cee1b1c48780f504b100760da84fb06ca00745d5807712360a3c220401da06e017400e905f09fa022c16f81510cce088c26c802303d90076019823304320b5c00e9037045a0cfc15a85ed083e037403980d28067192c81086d3205600ca01acbab2192432c15382b509f226ec3368439008e1b1a019d03f011d00764eb85a100ee1aec162400f802e325c00780af00262a34648811f0dfe148c4ef8ab1055640dc82f83971e8e0b640018eb71c9605cc11982e70342136c1fe83d500ca3f3c27b8fe50d6e1b0c098801900763c0c24a8f0d0e2e3f64042803500ba192c0fb8c9d1756156c1ae80330b52408481580c7052a076400e90d916ca016c2ad86090aee42dc1148087070a43442e980450e5a433c33990bf01d242b436590a680b700c485390ad03aa162402290cf217e42da019c0170006004c64b823305ce01947e78f4705b23adc725817309b60ff41ea8fe50d6e0e5c0d084f70d86003c098803b1e063c3438b8fd9010a32745d58c91015e2a3408f86ff18b2313c55880d10ab600641ae8035055640dc24a852320be02ac228805b089a16fc1c090210c1242dc07f85d300c6436445c8d33029a1a9c29085b516da19842b8815f04f619cc0d3844b048605944dc89b7039e112200ec5a92042005c7a38003192e08cc1738eb71c9605cc78687171fb2324407f90b6801f32445588013151a005c0018c9704660b9c0988383001e01947e78f4705b23adc725817309b60ff41ea8fe50d6e021401a8fd90b7e194c1768397034213dc36180190076126464e8bab098e156c398806306ba0184304805d04de113481080312056429c06381eb03ea074404d90d90a4200cc28b801d20be0a5485681d50b12011486790bf216d026e85381d102ba077c09c837521a21b4c85b4033846604c400281f902ee0a34252847a806323fc0188b83095200ca047c499052a18cc85684b3217e434c10140658026005c64b8003046604c46488a8d017a026c55890d9084201944f2836906de148c058822302ea054a032c017192e000c1198131017a026c86c85ef00260b9c032808f0156029c25b84a5042e00141414065817a016c03240bd802e325c0218003017a029c05040bd802e325c09880830705028625b81e08137004c00b8003192e04c4546803704660b9c6488ab1013627941b8836906de0fec05885230e46153c6278c59070a16fc64e8bab0ab60a8c2e984c701a2) (ReplayFast.packedGroup 6 0x34c00284f11922033c5d9831e800b278c4ef845d0a3e17ec25b8233006e04fc2338bb3044a071c10b8399000a09fc1c08607025a19e41298c9c80432a3422b8c90803f069401c80311921002e00f80030016326c04d89df13c606945d98c91063e033a00fcc991292002c64d8a8d0136115c64840118846178a005cc99001632744a48c91011a11f43968355069607ea005cc9d0022326404d800b193e06f431181170d9900466488c9f193a002c04d8c990c46252404383ad06361e3400f83570016188c04d8c99193a021c1d6878d1292195c35f84f506360bbc3cc85cb01020d5c2d483bf0466172c0de806b08de11843588065002202ac01585b90be208ac26c85df090e08fc09481af059d007e18281f1122a25ac2cd86fe80173264001894900163274006cc91001a129c55887fd0db100365d98c911196131c33b80b309121652005cc991292026c00587910ff232745d6800d0006002c3c888bd193a145433c80df193e0d5c2fd829101b2084c170860d004d0036317802104fa006c3108b8704de18241b08c9112920314006400b992232644a4809b193a2eb40058c9f01c62b2433e84130b261e5435f83570b520efc02f400b992232740018f471d92392c04181e707ae0f5464c83a11e32026c7e7905f193e0d5c2d4806f0016000c64c809b0466327c4a48a8d0aca115c4ef8031034a00e416085fb027e0142005d023077e429c154800b1e8e09a427b9037020e18cc7258eb70e2a42dc64e8e3b003e1a842a480530c961b4c259805f008e01d405881d7027201ec86490cb09f22d0429c805c80bf08cc64f835708be17ec22e813f0a42159c2b5807f00c602ac01582e10b82035c14984e700be107a037cc9f0b520d5c3ab8bad129216cc3be8b8b04ca14f45ba82c104de0bcc30480ee803f007c2a5806e81eb327c0de81db01560c3a079cc9115621d0a077c8cb0ae503a63008c9e8137326404d8c9d01d22d8c26181a50aca3242074cc9d0006129c64840dd8d4e327c54688cb0d121a5426386090b7e1cb422780dc81c3159434482c081bb0e9c2284051993e11742d4807f06ae117c179860900a215aa06cc45f0acd00d664f845d000616a403f83570c120bcc01a8c908137326c634809b193e16a4150409b993a026c0018c9918b2313c4a48c9101a31d5c5d988cb094e2ac406886d90d6a1ff442d409b993a3244001809b0f32129a04dc0d918d2326c64c8c9f01ba026a05bc6950111026e1198c9f00060d5c4658757175a16a463486490cee1e545b187cf01c2243c48a80a30e5a02dc04d802b00661362070cab10cee232c5d689490a7e1ae431e8119063226d408485bf0e3903761ab88cb175a25242d9829f058209dc35a82e281b3000c5b68c9d094e3242069c11f08d6324200fce4b02e6007c64840cf8b360792028c38500a1031e2b280310c81030e0e6816e8107020c0e640c18f22129a05ec2bf0b8d02e63c683130db100c65d6803080fb192c0fb807c816f232c1ab812f0d6a0b8c23740b58956192c369807500f604e404ec1df18d2075a023d0a7055240dc023809c810f134464f81bd0d9901f6043807c8163189c1b5407da14e01f2054c46306de0b2a04ed03f0139028e48a89a504a5027614a807d83de07cc03a807d03ad02162f68084811f429c047409b8ffa09c204cc1c905c61ac204ac09516e21cac328409586be1b12048c8cb098e1a542df850a811f07bc0f9807503be01f609c807d216e158a045c385118613ba043c087096601d40eb813905ee01ea042c07b0271001e05c81e91fb6001a020c09d01460102041c1e7099a11e203ed0d305a101ee86882d080f33f6c27f4075a1b20572039c299031101b624e819e80cf18c408e40238a42008a032c2f1193d00b65c4802c80c703f464f406183fa024201ec03d012101760e581b680b71f743f083ca80671034019812a80a740dc15483fe80a332745d680c0808f40dc154850e808b08842ae404381b60fca01dc2c10c2d00e616083ac806b232c64e875704c619ac07c40338fe2093a018c1a50d11008e29882ef0dcd00863c88b7f1742101a00ec74d0d3500661968c90802f19dc39440138eae2ee433b88cb04c5000e0018c9e801f0ce40a1400392a6005c0078c9708ca118c18882ed02f2000a006c0670685000e00b8c970006003c23284630622004c64e845d026208cc64885650032326454684d1003a00340e382230562180422b89df0c2d007626c802b0c25006600b8003192e04c401b800f0466119423184d9062205e4176400f92a6003c00c8c9d0026005c64b85fd1922180464c8a8d08ae278c4ef85fb1562183c57086148033007400b8c97000604c41198019193a003c2fe85e70be218040098c91006e12dc08185310aae010c11c81990142082c097806d0ae207f41e38297050a0b0c2798ab1012a0cd42ff80b708a61b9436f86bf0582099a00ecc9d002e325c00785fd0bf618040098c9117562ac405b86db0dbe047c16082ed072a0b341c28245018a007400b8003192e003c2fe86010026324455880b7023e0bb409885fb193a1b6c36f82c1072a0bbc0bc8556803b326426e8a8d0d7e2e1c37c83fb0ff61d5407984c510b2131c3788609183e1a4c12e850508a61004056810c801f254c0078c99002e325c0018233096e00740418043044e))) (q (q (ReplayFast.packedGroup 6 0x1a8c09581a5001e0b0426f81a90052182402240158002001464f800709fa06c464d821d193223cc0d285651921004e64f8007037a000c64e8757001a0004057800506d213f40bf82b9036216fc073843b043a32640058bad038e071428a85130cf200fc1c08613053a07b41468431002604ac0c6811302420ee430484448027026426f829b0c120eba005c1bd0eae326c2df89d7186a01dc078800b0a3634c4275400d91963242005cc9b037a16fc4eb8c3500ee140428d821a800f00040058c9b000602bc272823307ce0e1464e850b0eae2eb40068001000e32740488c90801b02240708c908017001c00080af04660f9c1c2862d027a173c00184e5193e32745d685d10a161d5c05b8c90800f000405785cf003d00164a98003000a1e445d9821e800b254c0018005001a3272002cc9f00062ecc1198001015e06f40ed8c9109ca022c4a98017156229e400c40018002324464e80030181000600180051922004c0108c9d023e00040748ac90cae0092000c00b002a00840018c91000e004c0008c9c804b00945648757175a232c33b8489099203cc05187cf01aa06ca000cc9f06ae1d5c5d6811f119600dc11984250cee122426480f3094e1f3c0d280cd0f32095c000891502da0c44202804e804b232c2448046804300540058005000e004c6488233084a00dc02480d71196009401380e9006e08cc212895309120e3c3cc87950c6a0bbc17f85df0042155a013cc910026000c0168003119612245d9895304661e643ca81a509ca0abc18a85bf004d00b62538c9c804f19dc4658c9d0eae245426387cf0366036c35c4025804e3242010c0250be90056002801300963272009c00b000e327c010802d002614c401b8233096e16a4144842506ae0054038861904aa13642ef803c8027000c6488013193900b664880278006232c64e8489008d008664f800b0a62001c2d48289095e000c64e8021004e03a46278c591ace007c64880d1002a0c442988037046610941c582090142095430c802f00c1009e0038c9d000a000c6488565008e197c4a48a8d08ae277c018803a8043001c64e8c9f001614c42d48289095e0014001802101d2007c0168c908043000c0138c90803f327c2e581bd0d620dbc188804c802f327c0de84e5056e173c00d84ec801f1e6418681a4800f001c0018c911936327425f80c6800f327464d8035001614c464880071db6000c2a584b7193e159402380a90622000c3ab8bad0aca232c1198953094e024c00787990f2a06945b1815f01d20abc15b85870b7e00ca003c0351936001c0058c91096e327455689d70aca000c4658005193e002c2c8857d008202a4188804d01d20ab41608017012e256c48b85e906ce28142234017858230d43ab8bad034a1cb428980950d1d001e0018ec9006a3adc0038f03030e16047a384970179003e0018757175a1594465800b006e08cc4a984a7012619dc3cc8795034a1f3c2ab82c106ce057c2c384690fe21c7c00e837b1416281422a86af0e21001e00380e9193632442b28003006a002c0028f031e8e392c7648eb7030e16040e6811106a20f540918c9d0eae2eb485b9037119614c485390211936003c7e88549004202c425386771c761e643e781e908b2155a007c949151a115c4ef801e800f326c6488565000600d400584b71d6e0e840028f47193e3274023833b01520c44725804d1e323c0c76481870b02030c0e6871500da0f540c58123193a1d5c5d690b7206e232c85390211936417c238800f1d92061c2c080c3039a1c5403683d50316048c85390211936417c23881b500f217240398633002e0bf471d8006801f06d472f8e5d013e01e405f80e5054e172421a807307fe003a026cc9f037a172c2a783710d61011e2538ab10171005e85b8c9d214e417c81f81910c96005c0474035800632440098c9c804f1df431b8026805b1594465802d0efa2eb43ab863701c21a240628211006a0b54328845b02be161c02d80f708aa1a9c34a86af0866307c2c74035975a1df42b286890c71009e5d6856501c21b12010d03f2042326c82f8073032218cc325807d002f1b4c14a84b3209641342b4807514a6021404e400f8c6602d2002cc9f08ba002c0028017193e0d5c00780fb193e17ec28f804d0acd005e0078c9f1936008409f800b059217ec292851700062f0464e82c9015212dc188838d192204b40a98017062e2dbc3c68b6d06ee1af2010cc9d00061df42538c90802f068c0a9400f993e17ec005800f096e005c0de81db0156083200bcc9d12a6000c006400f993e17ec001813f1766003c0de81db041e08a405380ab19220dbc1c280170275003e4a98c9d00060032002c949001e002c292813f006e18141198055000a327c22e8c9b193e16a41448135084a0d5c1378273072217040d5400f800a326c0078c9f0bf6172c1ab806b01e9003e01080051936327c2fd8c9d175a003c5648034801f117400582c90a3e326c144800f0b52015c1394021993a000c0064005993e17ec22e8005037a0dcc546852303b5001601080051922000c46585650016327c22e85fb082e02a464e8bad16da2d9428a86890faa037404486790c12054c260820b028e12dc174858a804300140018c91189e31640688c9c800b327c22e8a8d0bf600140de837308ae3242002c0030042278c4ef8c9f0016) (ReplayFast.packedGroup 4 0x6c1f4400b8002001464f821d1931002600388c31921001e64f8005000202bc001821d06d2326400385bf037a071c27e81b102fe326c15c8c9d175a1d5c006800f182600240078003000202bc64f80050876087464c800709fa06c41b4817f05723274006800b037a2eb40e381c50b7e2524119809909be0a6c304834f075e14f4015813d0b32136433c801c8013004c53489e313be27fc00481a50cba19e401f8613069e03ac42c808903060b0405283f28027003c056800d193e001c0de8001000a13f40d880af193a000c3ab8bad06d205fc15c821d193225240098015086203b40658b4f0bb604ac05d87cf0192010a009c00f000600040578c9f000a10ec10e8c99000e13f40d8836902fe0ae464e800d001606f43ab8c9b038e16fc28a85130cf200fc1c08613053a07b41a7828d0b8603ac218829b025629341d8400f801e32440028c9f000e000427e81b11936278c0018c9d13be0694253400f801a327c00381bd193a1d5c00080af000a0da427e817f057206c464d85bf043a32644a4843b01ce004c3cc87950f1a003c64d8c990236151c3518b4f05d1003e00a84310616005c00180130f321df40068c9f000e32743ab8bad000202bc002836909fa05fc15c81b11936087464c894904660c2c05d86a30f9e003c3f88558802f)) (q (ReplayFast.packedGroup 2 0x2bc1be80e10072019c01182dd027e117428c8517020a1c2c2a68169035a103a007cc9d0016326c0018001000e003431f800919221e4428a8949175a319c06286e100b203842c281dd11421a1c37b840a801b327c0008005043a3262005c0070f22327c002800118ce002c4a48c9d175a16a40d882dd09fa) (q (ReplayFast.packedGroup 1 0x1a464840018002000c2fe8c9e8007000464f83691922002c64d800f13be278c00180070f2232745d6800900020014633800d0eae1f54008843b193e) (ReplayFast.packedGroup 0 0x6498c8f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080008008000008080001000000000000060008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080008008000008080001000000000000060008000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080008008000008080001000000000000060008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 102, 156, 175, 183, 207, 219, 235, 242] 0x4080008008000008080001000000000000060008000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
