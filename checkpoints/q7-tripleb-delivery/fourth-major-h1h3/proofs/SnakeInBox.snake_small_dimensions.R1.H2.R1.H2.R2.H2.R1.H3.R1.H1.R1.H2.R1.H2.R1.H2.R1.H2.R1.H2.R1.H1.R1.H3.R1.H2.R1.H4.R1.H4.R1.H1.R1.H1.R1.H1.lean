import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e851) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c434831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744a81d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da374688cd)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1141d9)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10ea1b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc53837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f851) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10d1e3)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x106131) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c861) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842c851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b859)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x105169) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x10616f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x107151) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da39462865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0xda1a432825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e42c839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x104131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xde1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7506a)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1762b4558a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e1d1)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf61ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646b899)) (.fork (leaf 0x19224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45a839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3446688d)) (.fork (leaf 0x10416f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43b869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842e859) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4d81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10317b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1722d452895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x105177) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141dd)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109151) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1b235c6a859)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc3d445cb8d2a21522e4c7250f51171e3d687130ee517162b086350c55170e0878b528b83393c0008e508b7f350c38d8d448b73023404345b583be1dd2035c34d00d60d522d7ccaf196216b631f8b568b4f34d42b38d368b47354c6aa81818e621ccc5ac818116c116866a18ba51a8916766b78d71035306a43a88b548b3735842be8d62818f1a2c0638b5a820f348468f8cf3173e33d207ecd0901fa342a005c00b1a36342468582fd001616ac2db8d1b020e332466c8ceb001616dc17d8d1b020e34746808d0319e633d46738cd70b7e331a17eccdd173a337a083cd0b1a1232fc5c98cc08017170408385b719b616ac66685b5197a16c465682fd0b3a16842d185a70b36002c806900b1879002e0058c4a8b37166c62c45a78b5a318a2d1c5a718e116862d18c808b3b167464842fd8b5e327a083c5b70b560bec2d885b319de33c466e8cdf19b233246658cbf198232e46538c99020e16942d08c7918f631d463482fd18cd041e6448c83190a041c2dc45c18b6e16ac17d8d051a0e33cc67a85bd19d6336466585bf996e32bc5c78cb08b7b33d46798cdd1732337a2ddc5bb18ca156463345bb8b4231a22dcc6cb16a516de667857b19a116ae17d85b519750bee2db85b90b5616942d08c8b191a321463c8c7b18ea31a417d8c668b7316cc64d45b78b6232a22dac5b50b6616bc64e45b58b6232aa2d9cc93000632522d8cca10ac2328a2d7c59d0b56323a2cec5a30b3a31fa2d1c5a70b4631ba2d3c5ad0b4e31822d6c5ad0b5e402c8048c3a8b5f002c62445ad8b36315a2d5c59d0b4a31f22cec5a30b3a31b22d1c5a70b46317a2d3c5a70b5640248038c388b57002c62345a78b3631522d2c59d0b4231aa2cec5a30b3a31722d1c5a30b4a401c8028c368b4b002c62245a38b36314a2d0c59d18b616842d19003200230ca2d1c00b188116862cd8c4e8b3b16742d09005200630d22d0c00b18851676628859b969a3132005cb49187d00260048be7001516160048be50015160e0048be3001516060048be1001515fe0048bd50015001e0048bc1001500160028b7f000d15f60028b7d000d15ee0028b7b000d000e0028b79000d00060008b770005159e0008b75000515860008b73000515660008b71000515565a78b4b16d514f65a68b4916d114ee5a58b4f16cd14be5a48b4d16c914ae59d800a8a532cc4005452795b2002a292cad50015148e569800a8a4328ac00545139452002a27dc8f7000d13a647a8006897f23cc00344bd91e2001a25ac8ef000d12ce4768006896323ac003449991d2001a24bc8e7000d11ce472800688db22b4001445d9156000a22dc8a90005116645380028897229400144498e8e001a223c745000d11163a1800688831d0400344398e7e001a21bc73d000d10c639d8006885b1ce4003440f8e6e001a206c735000d102e381800288131c0400144078dfa000a202c673000d100e3388006878719bc00343b78cda001a1d2c66b000d0e7e3348006872b199c003437d8cca001a1b7c663000d0dae330800686c318a400143598c42001a1a4c61f000d0d1e30e80068643186c003431f8c32001a18ec617000d0c6e30a80068633184c00343178c22001a18ac60f000d0c4e2f0800286231774001430f8bb6000a17ec5d500050bee2e9800285f3001c2e8800485eb001c2e7800485cb001c2e6800485c7001c2e5800485bf001c2e4800485bb001c2e3800485b7000c2e2800085b3000c2e1800085af000c2e0800085ab000c2df800085a7000c2de8000859f000c2dd8000859b00242dc800a859700242db800a859300242d9800a858f00242d6800a858b00242d5800a8587169c00442c18b4a002215fc5a300110aae2d0800884ff166c00442798b06002213bc57f001109d62be800884df15ec004426d8a520022135c527001109a629280088473148c00442358a420022111c40f001107d6206800883e3102400441ed880e00220eec40500110766201800883af0c8400241d3863e00120e2c31d000906ce18d8004835f0c640024197862e00120cac3150009064e189800483230c44002418f861e00120c6c2df0001062e16e800083130b6c000418785b200020b0c2d70001057e169800082af0b3c004414d859a00220a5c2c9001105261628008828f0b0c0044145858200220a1c197000905060ca8004827f064c002411783220012081c18f000904060c6800481c7062c00240df830e001206ec14b000103560a4800081a3051c00040cd82860002060c141000102c609f8000815f02c400240ad815e0012055c0ad000902a60558004814f02a400240a5814e0012051c0a5000902860518004813f02840024085813e0012041c08500010206041800080ff0204000407d80fe000203dc07d000101e603d800080ef01e4000407380ee0002038c073000901be038800480db01bc002406b80da0012034c06b0009019e034800480cb019c002406380ca001202ec063000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2d5c1ac8555086e11143f24a598f4a103c1ac855494af2d4c1ca84030da920a652a88290f1d1f863f08b56881f1e8420787a494ab20b441886dc94a70e641c7853c94a3223c39487a0906b37dc6fc883516ad09161228b588ba32d8c28385d0949f2d540d384eb03c51dbe3b78b54835306a43ab8b5a949b1b8c2aa4a4b86aa01ac5af8457089e074c09f853c89cf13742738b6c9493217c42e886316a22d54523c04501e128f647089b294772d8c27581a3099d1afe35f8b50947305f411d4a3796be138c20e844e946b1214243853c946702f405f852e946310d4219852e86df2d4c36b836f0da528be332834e945b0a141478bbf10a9264e4c98b5c9457155c20d854c945326cc3b489a8944327444ea855489cb13945b14a0382b61de24efcb5f090e056c22949d996c613545e784ce93af2d7c243815b08a9274e5ad82b703361c024e5cb51000600fc2aa80f701e22e3433649c788fe2ea423c49c1942628745b746718ce2133a4d5c69b13c1269e5ac854b0a8208ea12acdf704aa37e24d2cb5b0ea6212a4d1c9010a75268648089e292df2d6c432896e933b1a0c4f148439f9a3f3c4218aff16b9266e3d48bef0f4d2646432884a92ff273c4e4855492df2d6c3a6867b1112214a4b6cb6111aa227c54a8a9716dd25ae6d48dbe92d31d2c385493f8c96203249ec8b7133124e64d98bfd1359044e0898b52926f2d8c213850711dd24c64cd8b5c925b2384561875e92572d8c213850911dd24964d98bff1361248634189e8915b27fc456491f850a2d6a47bca8118462a1247acb53056e0452479c72b14f923c65b184cd17b21342477c4cd16c516067dc85811f7522c64ff88b091db2ee414248eb96a60ac408a4769872a1da2474c8fd13d1239e7c48f8b11cb2a6c54e85549197238458c89a891932d4c463c2bd0229231608a8b529187155445f899a9127286437f4787911e224c2e146598cb22d62087cb531722043a32ccb610e5e1e1a04ec09d0cb22d4a460cee11de922f622c853a91773d342bf8f4e91573f6445548b996a60adc087481190222d6245ac8d50aa922c633e88fd13d122b634488fd13c9201e4038fe29157201c7f043d187a22d72454c74b114f1cac38b4899911e222444c87bf16b122965418b608db71b645f786da91472d543b784370ed9227e5b08a7f18622a0a415cb19105519de33b862a913b234c4d847f1964e1fc244dc68913cd0f461e78bc707a121663d787b316dd14b62c0852c909b3e242448f8a8a5b136c24084fd0a59210e7e6855f1f9d20fe56484cc9077252c5f98948905723844d4482793962dba403cfdd0b063f7a3fec901116222ba3fac72f14f91f6e3ed8b528f7b27fc47e87bc8fe71b9c57047f18e5e20223f6cb590e322c7438e880d085a15523edc6d318021b523e7c4050aa91f3646c853a8f931a0c35c47c791fa1d123e2ca1513611efe5ad822b05051ef633e8793943e27923c8c7a1182a1e8a3c7c95112a62dba3c6c48316d91e1e5ac8b61163620223c1c4030aa91dae5aa876d182a1daa3becb11162e2dba3bdc8d912811de62298bc708a91da627d85548ecf37dc1258df88ecb05fc28482008ebf250c61389408e7f2d44432873e850f0a1c5ad46c38d862d723a8cb610dce174a141c28316b51d1e341862a8e8b28544f5465b9112213204ec09d0cb62d62146cb5b056e0a323a1c28d16b51d0621085d28e7f2d444ff86890d711cf620984d286530ca4192852e8e77155436e88d312911ce6049864116b91cde5af844f08ae04fc242853c8d5f0cb435747358a12142c3d04733811a023c57e8b5c8e632d542f987b10ee91c764d48499135d1c665ac8b1d10111c5e2b3870d0e091c560bf84748e232bf4571470f96b205cc122470b8e561e82381c8dd13511c061468bbb050d1bfe4d88c25135d1bf658c89a88df72bdc55c8b3e8deb002455f8b1516851bce5ab895112a61f8c3f58af715e22dbc41486ef904e1b72376c94518462522374cafd16020f2a373ca3f148214ea36ec955129e1552365cb5b0b2208c40dd82828d7b1af45a8456d8ada2cac5ac46c193721b02364c9f713de2dba361c66d132e1b064de85548d671b045a8466b8cd219ac357c32b0a5d023e04787e28d5b2d642b586a9813608ea352c72b14821c12351c6410c7a2d4407b868b8232046c29e467396b209145d582408ce310845af466f81362c745ac466d96ba264c25a89968cd72d4433483ed0a5e0b9c1a6466996a20fb404680ee8ccf0e8c1d0852e8ccb0e0c1c4853c8cc73ffc80745c18b82396a330c5c11cb119762e08e568c87170472a463f8b82394a2cdc59b1ad918e62cd8d6a8c53166c6b446278b36359a312c59b1ac9168e2d18d5e8c43168c6ae461f8b46356a30ec5a31ab1186e2d18d568b4f169c6a046198b4e34fa30bc5a71a7918562d38d3a8c27169c69c4611801634c2307c5b719b118062db8cd68bfb16dc66a45f98b6e334a2f4c2fb196d16c62d88ca68bc716c465245b38b6632622ddc5b3192d169664485bb0b4a31ea2f0c5bb18ed177e5a588ca8bbb2d3c32e45db9696190a184cb4d0611060e5a6818282c72d240b1405f969a017a025cb4900950bde17b8b5e8bb3278c61589e68baf2bf431e87ec8bab280c50a89e68ba72d8458c88e114f9174619384d68b9f28544f045cd8f56)) (q (ReplayFast.packedGroup 6 0x2c7c38a8b588d4b104c3a045c78ac21d1a004c009168511c62e38b5484772d64235847104750cbe19785ce8b8b159c35244cd899a2d8a08ac69b0b89018e5a9806d00c6045235dcb510d762fdc35947eb93c630244f547e996ae1fac5fc87e8821f043c08947798ef22d7a454ca411151214e4298b5a816715ec059447588ea2d82407c80f16b1202e4058b588fcf1f9c5ab47e58fca2d5a59fc7eb16ad20364068b589143001c45047758eea2d521e5c3cb16b92cde00088ae94ff29fc5b04a87950e2d82540ca8116c1160e2c18b3691f3001447c4a7d94fa2d82542ca8516c1167e2c2859e81e703cc5a846b98d722d4235bc6b716a1213e4278b5a9097212c5ad46758af619d24ccc99916b926564ca8b5c8deb287437a45dd813a17720c1c18103052cf600082e0932f265c5ae46238006188a227c44f16bd15fe2b3814e87930f245ae43cd879a2d721e7c3cf16b90f4e1e98b5c882315fc20847498afa1d2259dc561010d03b60768b5081ef03dc5a840ef81de2d42078c0f116a103d607a8b50966b156401a4323800a0c8a599c45716bd11362268b5e88a7114c5af445188a22d7a22ac45516bd11de23b8b6088ff11fc5b0447d88fa2d8223dc47b16c107a60f48b5483c7078c5aa4b31800601d20f2c1e516a9079e0f38b5489ab13545b144cf899e2d8a269c4d316c513462688b628e0b159c382423f847e2d62120c24116b108f611e8b5885a3001c168424384862d6226bc4d716c51dc63b88b548ee71dcc5aa476d8eda2d52597c585167d2cb60048b4295af21445ad47018fc62d5a086c10d16a5042e0858b5285130a245ad428b85162d6a36cc70116b51b5e36c8b528c57158431546d38da62d4a36ac6d516a5185e4298b5a8b671b5c5a9449190922d6a245c48b09222db217ec61705fa34a46958d211a3e041c56b82fd1a52041c68f8d211a561b945a98d0b1a1e33e42d98cdd018e337a56bcb5102422d4c6848d0f19f216cc2feccdd0d32337a17ecad70bfa342c68482fd0bfa34245968ad7162a16cc67d8ce10bf229c42ce85e30b762a4c2f08c73170a31d2596c5fd1a122b5c5a88cf519f22c542d942fd99e633e417e85b2962b337405d8cde961f0ac41474b0b9e1a25fc7874b0996b6212c60c884e960f2d6c43289a4960b2d5c31e8afd0e361f8a0f0c1e116a92c0e4fc86890bb12bfe19883330a5d1bf647086fc95f7278461489e6954f2d8c55384d295f3368c3da8da495e7107c29745a98012163c2d4476580e201943b2411182222d4a2f2c55911fe18242f245c98f5a1722576c06f0a792a4e5498c868bfb17f468947578eae3f4a56cc7571fa12b5e2fe8d148b3b16746594a7194e2330a56ac04300e20d3a569cb570c762d5c40c87e695a33afc1c58ec0959f37dc40e8df8959b2d8c271850b08261352562cf0d137e3c3a4d0c9ff1342278c481853a832f0d340cb834e957f1f0c10f85551577001429e4ab79c6a0ad47194ab59c0a381c6fb8df91bd62ef46f14ab39d7e255c760480990122d62558cb5101de2e540764aad91122122555c69510912aa642e884a954f24244f0450b958a142c5b04aa582fe11f2551c35517060d42550c2f307952a7e1798b5c952f2d641218a8308fa028451a4a958a12133244ac9490dda238c23d488d87e61762362c17d11062d62350caf715e22dba320cb5f15fa2c045ae82f3089d133626a8bcd099918464dd89b716dd17a65af82ef090a114a2dec63d0c8216de5a880f7170603ca2d7cb5f05e6155c22745ab96b2195c38c42bb8a22067c26c42b5911a2d6c15a82bb16b222545a945a796b60a4c48f428596b60a4c14285a3846608c429745a18e5e1e822cdc3df137e2d7223ccb5f0836138422742fb88f22d8207ec5590bc903ee5b0847d08ea0654471830881932d6439388171015002e2d08a950b36168c2d88d510b4e17a42d7800b05f616ac2db8d311a3e34cc66e85bd01f6337c66e8d211a3e32bc65880c90d422d4207dccb7199603f466f8cdd1a42347c65f8cc101f61b145a940fd99b2331c66b8ced1a0203f468b45af8b5e339c308810719f917a630881070bd2340468c800b1a652a560d68d7a8b43363c6c68a951afa16846bf4a958b62353431086390c3306b46bc45b18c322a542fe8d190b6217a46814a959a5e17f46898d091a1634b46908ba11a3d17f62d88cff19fa16f42d9c5a519c516c62d285af19d116962fe8a95152e16c42d98a930b492a5e2ce8cb4952b29c46624a93990618346424a919c82001c7214a8f9cf6001473e4a8d9d1224247454a1b9e86286c7a0484396be3e942728fa68eaf210c5af460f9fde16147f846019fee00247fc45e98b5e33b43078a710b5633222d7c6010b5e16742f445af94e2331a2ceccaf16ae32c42d7873916a106b66b781ad1ade16745ad87571ae106b65aa8d71035a2d8a545ce6d11c639ba541c23b16b129e629d890513c129d65af84130e6d29c665f809d198129be68f8d210df21bdc2aa4a6d9d723b347678ebf1d823acc5e88eaa94d71554534c57b0a79299e2f8877494cb1c943d34a63825e14f2530c819102e1b7252fc96316dd257e4ac895e94bb1fa45ab449d9f1212747c5495f92be155233cc6790bd6179252dc181013a201411d448f96ae2bf43f244379f12123c7c5440d96ae10b420687e486b3) (q (ReplayFast.packedGroup 6 0x316e5a8803f027203c2619c557186507a65aa81e3174607a2410c50b0a0e250240fc42118a104f636e8821103d04ee09e813b16d931663ae81a70921305e2488c17109d315e56185a098ab17b407e4c538eb61d6429d4c518eba133a627c1a30a5d313655e87b30f4923de47b8b60989725044a2849714b131263aa87530a75311e2f780fc882f106420b852e988b05ec2bf4c43869e2f141a94c418aaa1b7446a894a8bb72d7404985da987f2d7431d87e7080a265a61ec55f0aae2b9a61dc227029d30e60da819f16aa06a44c84c3788262d7a049c0930b5b16b45a84c35856a0abc4274c338abe2b8a5d8c4cf1762135a579c41d15e530be5b08b1b16b130b61738b3c985308bc116852e984f00f46094c2385d62cf260fc293053a213a60ec1790afd305610182070a79304e17984f7069930362128c098aae1532600c2af0526066c14749c7938e2d822afc55f16bd19c633884e116bd2ff601d81b716692826346862a87e70fcc5048b5c903f1e3c40f86dc97f727ec1f78b5c97eb27ec4fa89f916a213ac022834e88b7116c2368a7c97e32d744fa899290e72d6c3a6885d15ad1bee5ad875b0d3a12422e8c4e116c6104c2e8458593fa161443986fa97cf2d4407b8b8d01e12f962708be3864e134a5f0c17d08e92f6604880f296d73da47bf4b4d9ed23dea321cf5d1e72190a5a5cf131e492d267748f02968f3ba477e4b459d8a3b625a1c5e31d5d2ce674d8eae95233a6c75a4a8d95222a32565cdfd1c252afe6fe8e18956f1d5c6f34aa99ba2379a547cdd11bd918963128dbe835b06b46cd4a8b9b06366a535c1ad1b2925ce6c18d948c7f187455b8ec68c3b178c5478eb08bc725cc2f1861d0c7e39924b9ca8b1d39178e46685e3169a38aa466c84916963852424c843169237fa421c757168e37a23abc757168a374a3abc62516863702312c61b0c4a36aa03ac01b003a000c5a9868b00a6044c1ae80748c3706b430d8d968b73158400986670b7106b630981ad1b0919de0da8b5b033e06e45548b54806b003c006855900ae0ca401a40878ac202f40468229010d0fee51383fa8cc70e644ae8967071e29aa322c7bb042e2afa2cccb5b0eb6222434888488b2b18c42b086530ced15e656588cc8a3f2ce43224401967225ca1ffc40107fd01862008060809b1004026439d8a3e0e720b5c51f02d515de2bc8576895b15e425641698af205a228dc5990a3512ae2cc84aa861b166418642598b3209620c2c59903090a862ca82a082cb16540b245a58b4a2daa2ddc5a51a1e16ec4218d268c27169430986631a2116062c08756969f2d3c3ab4b678b022d9a5eacb4f16cd2f3e7c38f96978f3e147cb4bc19f0e3e525dfcf851f292eee7b18f7497733d8c7b94ba99e6219825d2cf0b1e412e867848f20973f3c2c78f4b9d9e123c7a5cccee11ded2e4e75d8ed0971f3af47684b859d763b4a5c1cebd1da52dfe3148ea68b83387c2e04b7d9c4217025bdcdf51c112de66f98e0896ef37d47054b759b8e37725b9cdc91bbd002e0058db696e3002c6da4b6b9a1e184a2d2cb6b0b4a33925b5cce119f518067f386008c733f9430046219fce3faa30ccfe51fd50bf617e8d9e8bc30bf46ce400b85fa002c6d045b18bc2361a17ecb6b0c3218e431082fd0b62353a5b5c5e11b152da62f08d888c033fa430048079fb6201a3abcfcb0ead2d9e7e4875695b33f1c56c4b659f8a2b622c0cfa30b012d3e7d0858095273e7c5494a719f3a2a4a50dcf9b14e1198679f86608cbb3cf432e48bb9e7622ec50d8f46917722ec7a94ab79d5a2a3e5458e988c5339ac31446279cd2189a30fce670c3d2a36731861c951718fc5468a8f1cc22a2c7384a8f951e39fa546ca8d1d19170671885c08c2b38bc30a45f99c5a17e2548ce290bc518fe5a6863f1522389c55b8e3695232a447224b4d9c222d2e6fd8b499bca2d1e6e78b459b7a2d0e6d386259b26186e0d68d808c2734942dd41ad908606b4312861b1a8e348c30941ad835a35ca421cd0d0cc7338467b459d98ea1672307cc730b39180633186010c1e3fd2300c6011ff9198e33188430c1e3fca421c6011ff516062c08fb710863eb22c0c5811f812a4e5498fb510863eaa549c5811f7d29c65388fb310863ea2538c5811f7919863308a1b1e95198645d8f568cbb197450d8f488cbb22ec7aa46438c86286c7a2464391763d42314c6290c862a2c73c4643951e3a1a314ca8d1d29189e3138629151639da314ca8f1d09189e5468e928c3f187c3138a8b1ce9189e5478e828c3f2a34748461d8c3a187c5458e728c3f2a3c740461d951a3a3a2e0c5c10c3a2adc71f461d9522393230ac6610c2a2adc71e46159522392a2fcc65d0bf22adc71d45f9952239222f1c6430bc62adc71c45e39522391a2f0c5e10c520bf46a5861e8bc306b46bb45bb8b76189c30e86151a9116ee0d68d748b3b17e4538859d0bc616ec2f08a928bef17dc0238b50884310845af4b419f5e142c7d84b019e6e3cd45808f3507de3cda580c9fb16b9053e2b381b102f2053a457c001120a236c4574aab96b6069c2d34a658f5a299254fcb5b11122aaa22bcb5f16022bf454f8456963f159c20c8155029d299e5aa87b114cd280e2b080b50136021a33cc5590cf11ff65af848714050b8600082e9082e0b823a3c0010ff91d0658c8b61163a) (ReplayFast.packedGroup 6 0x16fc6598b42956f16fc2ce8ab6908716fc2ce88428c7f16742df8cb30c7e3b626e8c59d0b7e29aa466c5bf0b3a23326e7c59d0b7e21247094dc98b7e1674312461b8b7e167430d46138b7e167430941078b7e167408347578b7e16743ab8dec96eb002c5ba4b7380162dca5eac60f17a91606307858096cf183c5b34a938c1e2a4a538c60f14e12eee5a08bba97732d045dc465d96021972330cb011e6619826e0cb411ebd36fe5a08f608d031a04342853a9b7b2d7c5b68c9709b611526dbcb51023600fc07b4db582fa15fa6d5c68f13c136a65af853d146a0bc42284da783c201a40f34aad955a2d6a6d0cb5f0a7a28d417784509b3f2d846cec17f0485366e2098b609b2f06a45aa81a716c536565ae853b116e264a6c9c1bb037a14ba6c7c4d31766135a6c6cab51b9637526c5c833105e15526c4c41116d9361e5aa8293034e07826c2c0f5170203ca674c8db19d1306e4ca8c1b132d360e75f86631d8136065b18511036e23ba69ec9f91a7935ee3058ac312811ce639c8b569af3193c4d64d779a421b9468f4d7596b606d4157828a9ae721c43b64d7196b60ac405c82889adf16742df861b15f225aa6b6c4eb034e2f762678bdd09a135ae5fd89e89ad32d6c14981a70e85359e1a78d65870a0e1c5b64d63942a27b22fdc9f513c5179e2fd85e701f935865b184eb033e134a2b9ccd50ae5357e15787429a8b201c5b288ab1ac123fe47d88ff0a752dc642e8b56801716fc5b88d451b22350c6af800a9a8b17840054d43841635f25a0cb631eb210847ad45bf96be350c6a28b410b7e2d5a5a0c15d16a9183e5a08b628b3b358c2ce85f70c1d358e5aa860f009216726b0cfed0c01357e2d882fc9abb1a3c328862a99c32d6c05c82b719c1356e04f808501e5356628384d89aaf1a4c3028c469aab2be46bf4d538a0e11d26a8c6930c0a03f26a7cd210242347a258c4b11509353634786930a75352e02b8d40896b12d423989b29a9312fc24b89b29a8f0efc1e380f29a8300e459a46d78dae0c5c3694d3f96ba0bdc69ec63d13252fde5fb89309a7712fc25989949a73142426c4d3791c22a2221cc70108721f9a642cb5710e23212505c30516790fbe1f78a0b16b934d601e8b349a67075c1f2853c98f72d5c5ac840d18f534c61a483210d6d1f6e5a986570fb512c62588a7c9a5f153c2a64d2d96b60a4c0d382869a572d8c0d38d2989c6133a693c2b716a534963d687230b99348e28589449a3b195c4094d1b8ad61532043c09b010d34665aa87ad0e2611c45f687748787025c65d436b86d60f0c2dd4caf89b62db236acb5b055e32ba1e1c37d07861b52655c7ad0aa90e564d48cab13660e542aa4d178f5e1e9268acb1d0cae26a21cfc8b3166d0dae1cf836b0da9344e7be8f8c904737dc4118df89a2305d423e4c0b96ae206431d85ba927f15742cf45bb96ae1f9460587e68b4b2d6436e8a61127d041e2d281070b75343e30780470b39343674f8eb28f97368c3e58da49a0f1c4c2ebc8710bad3416079806701dd082e6d1820b1b49340e64b8b3292731b0449c86ff11ae19342aa4d018ca614ea5e4cb6105f62f2423e4cff937a19344d74cfd9ed63df267dcb5716ba0e9431d848e99f3186431c43198b421cbc18c4cf79b461f0c6d24cf19b9a3752677cb590e461ea4222881099db2d64391880f088a1ea2675c11b16a520966fb88251bf128867868a211e1d0e9620283a5132d33a645b8b3699cf0aa415c8c9699cb089c114852e816702640594ce3928a30844a34ce196b60a4c0cd828699b72d5c40b829699b33b947764cd79b461eec6d24c9996c23de44268bbf1f023e4464c4cd5963215c45b04c978906325a669c9b3072a26a2668cdf7105e37e2667c29505222db240dc68b01e11c1e383870486330c643d44815902a206a666c60b16a531865ac881718c1332e39c863d01dd0a5e5ab8297052629743898b548273348468f8133027214f2664c7050a75331e2208a5c997f32fc5a94cc58a062db2661c5550d82234c4da4cc183522d5265fc2b70215206e40d8b6e997b3c1478d4cbb81122cea65ccf1b1e5932de32a853a996b0b8c16e831b14b132ce72e82f71cbd32c65ad82b7195f06d41414cad8a0e135a183c307167932ae46989b3097e252a654cca10d8226ba3dfc2b10f7d329e11a8b6c994b1b742aa8ca391a6252a650cbff0c9e320a64fcc0b0edd32767b78f811f21326e2cd853c99332f54538880716ca18644558638992f12045b64c9586360d2436a4c9390321552281c50316c132461588b52991f1d2c3a7853a991b37546f54bb197622d8a645cb630a1231b2644c9151075321e305892c8f072d4c32b89af0e3a1e0c36b4c858e261c02281c4810a0611f2640cb53144a3202641c6c10aaa234c4d94c8196a6195c30586d298ff18c43154bad96b60a0c5d6828898fb2d643918c7b902e203a63cc4490862203a461cb5d0d861b0431d88c298ef2d8c0d38c7596c6138c4ec42bb89c60aea635cc6b16c531ce329862a98e32d4450385f518df2d4431e88710d7131b65b181b511dd31ae0da851111dd31a65ad8291054e0a22586c86518b9157e586855f16b9259638083a514b925864b2896116dd319e28585111281319605580a701e9318e275804506992e9e11f8ba704813186393880e98bf217462ec74d10a9)))) (q (q (ReplayFast.packedGroup 6 0x5640aa8b551cae1fa45ad869d0ace1a6c29d8b5d10e6388472082b516b226fc6c58a8311be22cc468486996b61a742b3869b0a762d74227857f05ee068c5aa88731c420ad45ac89bf1506237c46842a396be2d845ad8b5d10a211542278a3505ee000c15180d103462d545ae8b5715fa39044ca85bb13a2362a151c00303ae2d6c34a8b530d122d445ae857f1b6a05c45ac868b16ae2bf4151899515a610e443441ed83da2db2468c931013a276c4d8486993a21552151c69f0d122d7457e8e1f04f32fec4c940f78b222d6c3448b5101262d7429b85430a8e130c26084af01ee1ce45af88690d122d4439c869d0ace1a6c29d86e704f226fc5ae427984f20a8c5fd89dd14960bdc46e8b3690d32d84428825881ef2d6c07b8e4890a305640aa8b5516ae21743a3cafd0e010a8e5ae899715fa2d5a13ccb5d13ea24f212cc57f08c6115212bc0030aa9051e21687a681ef159c34a8b530d122d4434f8b5d137e03dc5af815310d215fa07bc53d0d16010407a8b5717f61a7434d853b16ba2bf4498844b0e89024e2c88b5b0b0e14dc2a1853f0a8e024c71d8be10986130471b868916a238fc5ad869d0ace1a6c29d80f701622404227845505ee118c5b086e71ca503de2bf8e3316b61a742b3869b0a76240434a8b530d3e1a2467580f716b6159c34e869b0a7624040a3801b0006095c0aa8b5e84af2d5472b8851053e09e45ab82a31c4209644398257056a362c54189c9013a23444d68adf0e8d21465ad874d1cae396207bc0f71b6e341402e8b5517ee1d3472b85c3056a2142719ce3316aa393c5ab81171c81393e29e81af03ae2cca71fc3ed1cc538de71d85370a86397c5f084c1098638ec04985911c6e010c0208b5516a22d6c4328a6a9c6f393c1f68e5d07da2d6c71b83ed16b6007400d868b1c7e2c2271bcb5314322bec1a7806f1c7e38da72ecb571cba285457d4e4f96a2393c5354e5f9cbe14f40d781d71665398e5af82f31495394e46e8b3690d3040422a414796b61a545a9868916a21a7c4348bf7028e394c14c8e6316ad394e5ab8db71cc521a65ad868916a21a7c7298d0516aa21a40a5874d1cb1398e7208b54828f33ac34a869f0296051c07b805d0b85398658f8b5510e62d5a72fcb5f02a616ba727ce4f16b539765ad8b5515aa38a45844e5b8b9e285470cc90714f12f8671d80930b2214dc2a1854717c2132c70c4e5790ba2d5a496ca1512593956344869f19d6392a70cce5516ae2d5470c8b5b16aa21743a68e4314d6196c34f8b5116a6395c29e868b1c9539665ad8d3f15ad2e465ac8243172208fa72bc1af03ae2cca720cb5b1a7e21ca70ccb571c3239042bf4e558b5e38ca729c69f19d63612728c68913fe278a727c85f16ad39361f68c6297c3134c06085ae91bf237446f8be116c1392e5a8804107da03d2724c1af03ae2cca723c3ed1bfd39160d484d29c872d6c42e8b089c83054c5af4e3f90d22194076804116a138f65ad82b5182d38ee2708b5e9c732b0c2e94a3d942a28f271bcb5b1c6b1d3432d4e2f8a761b9c46e8e2d92022cda710ce2d16b538665ad816f1c5a2d6207bc6890d3e33ac07b4c2f8162053c0bd8c2e8127024c2708b5e8777217c34f8ceb1c3d0ee634a8b5281270eec29b85431c6a16445ad8e19077214dc2a1853f0a8e024c5b88b5503462d5c42f8b51007e38a40368e1f0176285457d40938776024c710844e81270eec0498b5f089e05643808add077638bc5aa4e3596be113c59981531bd91cfe5a885f50e7d1bee44186fa9c6705545af4e3196322baa675c6890d2a33ac5a84e2f8126113c5af8159167e02c45ab80030ace2d6c58488730d3a1a6c69f853b1b16233c3a34e2d910621ca713cdb516b138860aa8b5e9c3f2d4442e886316aa00fc0784e1987720eec049859116b614dc2a1853f1c3213042658e1f0b222d6c344832e9c3f2d447168add16ae387c713853d00820d2c0388e290e0238847154e2d9c320ee41dd856716a22d5c70f8e2d00820d2c1cc8b5b064e2424197869d0d3614ec50a88d9107538b629e819303ae11fc22b8e0a9c572d540ae81e49c53217443181e29c4f075c5994e218e3611e270fcb5f02a611e270cc3b90776292a70acb5b1612217c5ab4e1382e2068c2bf4e118b86027c085415d82ba2d7a05dc0bb0d322d4a705cb1915d538267558ec91d962acc74b8b3898e71a3c6394d1799aa2b9a052c0ef014a03c210fc8811a2d085e6d18da5042e087c29e4a4d8dc22932374c6e905e62d7a6ffc2f309c20d326fec1e10206078a4f2c8fd13fe27926fdc2ed06a937d630585b29be7047408f8b6c9bdb075c29e4de989c22d7a6f3c88918bd37962c88ae29bbb2d7c24282ef08991fce58d87f29ba7041c3098d4f1a1134fe15a88830485343e1a58bcd06a5326650f869513c12fde5fd8a2713d5196e34a865a975315f42aa4b6996ba2bf469f4b4f96ba2fdc4ca4a6b96b61a2458446258cf6185a2dfc5bf1b222d446878cf514d625ac6aa86248c1f183c64c4b418c1e2d3a580cb011751190e5a08b010c85286e3078a1a91772c0445d4a8d8b7e2da22f1ccb3151916762df8cb30b3a178c75a461f9966187a424c5bf0b3a212470c46279966189a5bfccb316fd17862df85e08b6316fc2d841ad8b3a16fc0d642fd8b7e0bf230ec5bf1966167430e4b438b3a) (ReplayFast.packedGroup 6 0x2d4a45ccb5300b622e25d3cba716b11afe5a886bd17d21afa655c7b119553a0678683e51e1d39fe010801f1a42347c09c812316a235dc5a94e7d942a2bea73dcf05197332e432e4e79909a239c5b043979d7e0e5c7604bd19d820e4c75f4b4b9d7e2f4476046439696190a73bcb5b0e9a220c56b4e7596c613ac73a49a39206268a73ac75d09a539ce50f860b1289328e50a8ca29ce32d4c50f86d298072d6c2488c0315ad39be09086f716a139b64068c0f101539ae2af8b569cd32d8424381771791399e34186311c9d06960d081a50a5d36166c28b50826f325c0988137146907160e2853c9ccb3c346998f0e9cc32d646f08acf1cbf37ac7004d7396aa17d46b94dd396a233d46e94c9d94e236fc64e4e5d943e2d4a602c5cf180a1d1272cc9eb180a278269ecafd1a79395e12a876716d902ce34580b29ca711d40ca847c8adb3f5c2b68fd48fe31fc45ac471996b2195438c4e4f8caa18aa724c3a105ce0c94505410596a202e40828be69c7f06f4006832d0076209271dc4e105de0cb471bc03b0699122e08e811f09161a2a718c6951b6d32be26f8cae9c0f036406d81970d152ad67038ab51bc237aa70cc28b172e0a0a6dbca1915f51b6e36d8b52971b289c57d4aa185ce0d5a412c52f14662cd207ec6090e9e17ac07e4823904620942aa4495892a2db22f2c74f0bc926265fd89ff1a1d19e63a786788cb7196c5ad471b9bee362c6fc469f96aa0a4c0f1421d9c32278210cc35117860d3a0b8c6e71c61057627081ec82b32fec4fc8aa116b9054e10c821d16d903de0ae871b16a9024e05a80b70a5d01d62c88b5b0a6e150c2a2809300ea36dc07b8b5f09c205c434f869513122d4c5c6815302aa05645ab8b5515022174068896514ba16b42248e3316660bcc177853d0d16000c020855501ea13ec5fd8930971b15142a185370b222d6c04980751b6e05c44c4869b0ace1a7429d8b5f09c211542448b610dce2e32719c489094a2d8429e8a9b04ad387e1f58b6c82e32d6c70f817116bd387e584886316ad2a0657e8a8095ab065c56a853c9c2b2fec4f34e139b7e3dba431c85d10c6382e5aa81a3087910461fb841081ef16445ad868901ee2c226dbc5911b6d37765e183ce9b7b14445f24db796b62d4434480f7161136d65b0850908e9369e5b0850908f901d62c88b5b00ea2d4434480f7161135262718b549a0b1a7434d853a98f72d74178816e988b352441d4a2f8b5a2fc2468c10b172a0432434c09d13510e660d88c4484b32fec4fa83ce82a32d6c34e8a2e81a32d5c0aa815916aa2174380407582a22b7c2c8853f0a8e01d4068817116bd01d62b3859116b601d4167869d1cb505c60aa88d081a302c4060856716b61a7434d853b0dce11745b08b5f1cc20ad44418a83013a28544d4407582a2159c2c88b5b0b0e163429b85430a7e05c406881a30972132c2618b550eba01d434d8e4316ad01d654f8b5315be14ec373845d08da2d8423e847516be16bc6ee84870d16396c5ae8b5f146a120c54f8075013a2f8203acb5b0d3e01045af825916a6014c03a8113118a05241fb8dbc84b31d1450a8bfb13ea20ec1cc8c4282e3054456f8add0ace16445ad85370a86151c2bf818102e215fc0c08b5b0d3621a41978b6116be1384269850b11c2227a0b8c53b0dce11742368b6116be11e46da81710d8a21a427082f316b2368438c86890d3e33ac63d84c304b131ee00180410c9e31ec2108be516bd31ee2698337142a03d441d85ad1a7631ec2aa4be1942a26a2434c57f16b61b14434884f17c210f20a8c545012616445ad856702a21a7434d853b0a6e26245c64c11963a2baa5c6c90511b22cda4c4c69d0ace1a6c29d868916a20bdc225816f16be09dc42889890e8905460a88b510b22385249ec5ad0799054650a81509167241464c416f96ba0f4c5c683cc82a3164460885430a8e34145ab815111be2d640b7893d0afe068c4594d0595f6279c5fd89e1121234142c88e4316ad34165aa81a3008a13ac0cb853d15aa07940aa8b5e927b054c5af415196c234140a8893d16a934167098e4316a930462a385370a8a150c2c8809318222bf45ab4c1196ba22345ae83d316ae2d7c1788e4316be2d6c5aa81a309c605543bc857f020214f46d38be116112a065ae8a8105e62d7a4c8cb5b18922642540cb5d07da0f4a517c2d5059e28bc5ad473996c22a1c6088a808547014c08740f790be2d5a049c2a301ee024c5ae85910e722d7c5ad885102aa2d5c31a8a2f16a91ce639c8e4316ad1ce65ad8b5503461ce45f08b088e732d745ab873916aa13ac21e81e116a201245694be190c62d5a569c85f0c7a1ae239cc9f9087a2d422d6c7390b5910f65aa84eb08791bee37d8b5a945f2174624884a93b72bf4575493d9c862d5a46fcb1b15d523465ab88b39c862d52434c57f16b61b1460b443d808a0782151c0f705b2159c72d41ed864e28ba07bc09316ba16445ad869d0d3603dc37381ed16ad09de17b847883db2bf470540f781ee16445ad80930b0e163429b85430a7e151c5b081ed097209dc3628b5710e613ac5aa427788fa15fc21e8b5e83db2d845ad869516a61a245a8869f16ba2d7c151873916ae2bf443480b101a205c4362845503ae09dc51a848110e61a2c5aa8da71b0a0a640f6486996b62d5c5af8b6116ba11f451a800310d2)) (q (ReplayFast.packedGroup 6 0x2744d34a59851235c415a8b59163a349465488ed8c061ec43d241c38a8a06340c584d716c613f4282850b1e06133c724801700221a64000816107423be40e385390a962d745af84791e3e2ccc24281cb11da14e40b0818d16662d7c24185450316135c5b184fd0a0a142c78184cf1c921a642a5800107ea325c0e18545031a062c26b853902c22ccc5b18f1f08f2141478184cf1c921a6400083a11df2071c5ae8d050d2a2d4c2458b5703962bf442e870d02d1070e5ad8c69199e2d6414482a903862d4a476c8ed1606341434a8b530d16296413281bf038205945ab870d02c5296607985ad16ae2bf442e870d0e0123b65998b5f09061a645ad8ccf0512340c15482a716a62d640e1c60b14a235320b4c01700221c040b185bd02d209940e181be838f2eec50a8d911f322d8c2a58db90a72151476a856d16ba2b147718f2316aa35fc27585b1099e135c17e8d991c92069c2858dc516b638345b98b0316a233d40228f29153e2d4c6858b151a9e041c2df88ed1b86376c6eb8b771be22ad42e08e1b0c2a189c74586990d363cac3e389eb1d2e2a8c43c836916be3d9c23c8f1f16663aac0e481c716ae372c0e98eb71b462bf435180f7151e2e0c42181710cda1c0467d88c11c062d847bc8839173a385c4268e910bf22efc74f8eb314da3b7c7788f051e363af47098f811f2229c42c0880719f222ac56c8a1b1f1a3df47b58e831e2e3c047768edd1d923b044978a589e572fec4fa8c629d1739f47454f2985a60b3c34e8e5a9e4f00142aa4f2596b20ac412080e315053c8606c80db06993c7e5af847909c23c5609f8b329e2739244ec46d38ca61b4a788cb5d154627d448189ea9e172d8c27581a713b1354e6a98b609e1313ac5aa48eb96a62d6404c82b111d602ac1204f038a8a06340c58bb116c613845af4ea9963a28542ec8e5b0caa3aa47274eff96c205fc6da4efd942a23a277dc1811b693bde07b886d0f5e16d277ac09917153aa64bc89ae9d4b215c43e8ad69d47160476e88071dda33e478088ab1e2e2b647418a1b1ed6344a712c87d10a9388e38988170f5a1d2270fc3f51c3d1cb639687049b6332445d646938d262e6a5ddce25053a388a17ecbbb05fa2edc6cc42fd85fa36c25dbcda31b4a2edc6c84c559f12363c7c546858d0a315274ecb5715fa18f407b885f0e0139266cb8c5116b51bae37586f10aa938f65ad88830eba1242719c3011679386627082e906991c565b0856b0e2932b62138cac97fb06ac5fe469196a20fb40228ab08d1b024c2dc42098d1a1a4429d4205841208145b64dc196ae2bf42dd4dbf96ae2bf44388ed09b7b168c211857e91db36b457c820b9afe18cc5aa8dad1b5e082c6c88972850f2d6c47682869b672d744fd89969647224450e8b2316591efe3df8b5a9b3f22dc59b4d9b96b22c6c6308c93101d2ef63058bbc93872b1478b48279386209a6b6c6c10aaa235c4d94d6785ee0d525dec88f0b411f6e5a98a250fb52e6e50c89e096f72d6c48f8b9b05152dde5bd8b771bee37e46f78de3177a37826afc22b1ae125a656189689aaf2d6c0da8d5e99671a5c4254bb996a634242fe810689cf139c6b34b2b9d3a2d7a2afcafd0abe190422b8b5f027e110c1e480ad1bd92a5e54b8b60945b28b44254b0196022caa330c6611655187e3308bb88bf317e430f45e18bc236c25ddc2fd1b652cae6df8bba90eb36fc7b8462990ea3c4c79546278c4e32cc3148ea89177189c75248798c4e3a8a43ac8bb1b811976797865c8b6b17dc2da467f817619fc5a94571965615c45ac469981761a645a9429d90ea2d5c43c829d16a121d65aa887516ad1a5e05d869716a502ce01080b28aeb2d4408d809301e915ce2b98574987f30fc5ab4c738c6a31ca6a5cdbd16c52a067358a809a2f15ac68b4c2f856e38f206ac0d5185d18965ad88890c4933a658e8b59163233546cf474f8e9e355a5fec0b71a952b265b18ac91586366c26b48fb91f633a25f2cd6d16c5282631a8a0897532f945b14aa5865a2ff2505cb610ad62a922dcc00d0b7119e61988a0a833b01540ce442f885e3922302c6050cf117964ae8a5312ce2ea224ac5ef0bc910de7c48f8b086e12526c7c4a71c6510ae70c8b5a873310ac1cc4c1b98362d7260bcd8f16c52a2e60b8b5a8ba317445b145df85ee177a319ca8d1515171e31986550b8d3bae4fc867d13cd2f665ec8b509dd32d4c04c81109d5b3ab45ac4ae996322ba2773cb5302262e6c0864ee195fa2b9a76dcb1d15cd10a6214842b0a5d3b660618b3a9daf2bf45724ed394622cf2768c70d0e013b1e344888316193b165b186af1d8713842674a0b8852282a75ecf2d0cb91e8630587a080b3016459a44f989f2167a277cb5f09de12045994ebb984614ba75acb1d135d3ac62fa85f706993abe3d887a69d5b0ac43394d0396be167c6814ea78e3e1c1a74ec451166603dc272876c9d3708ac68d4e9981ea2e5c0764423884610942974c0d98123034211852e9d2b18d47274e9393f2279a063c0c3018a14ba05dc0bb018e2d425c4cb5302222e240894e9196022ee26a0ce971d3d067605b819d1a813a3e5e8839716d93a3630d8dc912d6082c6c84e819d022b145ae4e8b9c2a0d32744c9f913cd3a1e0b481c297172d4c0888b8b11893a1678b8e839b823ca445d4be981322d62091c1230dca) (q (ReplayFast.packedGroup 6 0x50c29e4fbf8ca23ea27decee116ad3eee1b78f349f7313dc1a54fb796963aaa7dacfb516c23f545948fd69f6b3f542b88fd69f6737c455a4fb198a6222442a4cc78aae39ac6198c3115cd2fae35e8beb0d6511262248cc6903b20741298b58983b055460e499796ba27e44cb4faf96c613ac5d84d8d96b2378c6f78d8c9e2710847894fad80da14f264ecf1b19393eae7098f809f532414483853a9f2b2a6c5af84e11f2938de1f68e369f3b0fb47ce4fa796be0bcc23c4c4f8356313a7d2cacb0bc53e8e29e804102b93e865af82f31f4101262fb804916a93e862ab8b329f3f0bcc1aa4f9d80820d5a07ec687120e03f27cdcaf31b26133a7cbc49709d21ce27cac55705e6106c5994f8785e611327c2cdf7049e37e27bfc2531b9637e46ea8e5e9ef72d4404883ed1b09374e15881a7052602e42c8828e89f7126427d873899bf0ac405c8d6899bb02ec5a98d0b1a9e186a309cb370a7517f605d86131ba502ee66e8cdf0bfa02ec5a94f759bae37ac58a4f7388e612f439c4f718c1628944a64f6f90f23ada64ecebd19393da66f9810e9ec72d8c2c88f5c8c27184c0838d771a153d865b1841b0b2231da3a7c9030e9d3d7e5b184e10836305a7aec1a71eb713ac2684c258cc620ea452c8a5184a2a127acccaf09ad019e17b82f31a790196033806f06a10176032805d06a13d5e5af853d05e21cda7aacb5102363cc27a9cb5b10be2c227a8cebf14a63b027a7cecd14da3afc7608b731d3e257438d8f4d8bf2380470b4f4b9d7e17947604f498d322fec2ec4d3d9a7a2d727a3c155089d3d163068057128d3d0e1e580a907a53d063dd87a2963f05f458f45f9977617e22f1cbbb0bc518565dd861496fb2eec5be45c19776170230ecbbb0c392d0e5dd8b428c7f2eec31f4f3f96be155c20a8b329e7b2c74570481b96a237f440d4f3b96ba2bf44c94f3999ca2d6220bcb5f0a5e05545af8417146a1de279bc4e116c5348e2838d229b7f2d5c31e8dbe9e6b287c6254f3396b6164436a4f3196a200fc5f34f2f96b61d6454f4f2d96c6109c2694f1196c6104c27184d29163287c4584f0395fa2b92757c51111e13a8e5aa80451b0d3a2e33d885f10a933c67028ab5159e33c26dcc00314691396272844f084310845b14d7597f6278a6b8c6031d5d33be6c58b56972f2d8c27581a7099d1b565ad8d75172e1b52676cb5919de2ffc6764d5b96b2220c29d87291021340e6d187d11b49334646989b9124932066688b5696e73afc4b38ec0962b380c6e58aa894b32d8c3a68f0918a1269e640888f16a525a6483860912811e364fa88fd13d515b63018967128507367bb84651ef1063650c818c838f3e247c58a9d18a907065b18cad175e24da0c6cd4d0a76240c4f4418b8eea2fb43b940f781ee2d5a0b4cf031df20e840b0818b031a00040e3856d031a062c0b083a11df23c0c0e38a1516c614e45ae8169031207044f38bfb1e562d5c42e81cd09c22d7a0e6ca4b0af607322b6cb5716ba2d4457e863d10e215b434186870a761c343f1456d96a2285474942c98f6217320e0cbbb0a9636e4781818d0316058400b83a11df2071c57c8d910a8a2d6c5af8d2b1afa16c46cc8dad1b8607045dc897312d6375c6e58a8f16ae3c8c7b38b5d158a3b54771816903123a5c70785e11b8a2dcc6ed8b770b822dfc6f88ab51c36185443c8b6309c2135c55183691d563adc5c188c1173a3a445a9860b1a1214e478f8b3303a604e400a8ec51c922b2466f8f990ada31cc164887119ea210c7018e170bf23a7c7598a6d1dbe3bc47828f1b1d7a384c72d8bbb1b962d5c57c8d91115229445b08f791bc621347c08dcf177e3e442f18a711c123a8a164cb5707422d740c5854516b606345af8d2b02c214e45b1847901ee2bf40b4818912ca07342ec41c187422d7400b85450a963c0c50a8001031a062c0b08ef9038e2d8c5af84e1002a3b147248ac903820a745ad8b5715fa14e423c80f703860a5414880b909ae05a40c48aa304722ccc6958965039a27a4483853b11522d8428289a70f1907367818545031a062c5b18b5f09c2005400b8ec51c92058429c847907423be40e38a1516ba2fec4fb89ef069a2c5477b87ad0f621ecc3be8c8283872d5c31a870083832d6c05c8a58831327d477e416996c605a42708b5e82d328545b18545074205840c5818d0002135c2858d7103161514781818d099e392400b80110d3200040b083a11df2071c0e182c9059a0624682869516a605a414e8265039a06fc0e082a1053d05a608f83a116ba2c0c1f580f1008a0e845ae8f030a8a06340c584cf1c92058477c81c716c614e423c8f1f16ae2bf442e870d02d106260e183eb059a0b245b18545031a062c26b85050a163c0c2678e490d3200040c4816107423be40e38a150a8214e42a58b5d134e0a2452c82b516a6182c6a6867d12d21e44528818105f62d7c09b85b701e2010439b8d5b1a0535c65b086fd06c235c4470850b142a18244838f1106d225026b8c53b0e561d42681c0a7047d269e5b185450a962aac5ad83eb1e0606340c584cf1c92135c0b083a11df2071c14e825b16ae2c545ae8b5715fa0a7450a85390f5a1ec43608479166603dc23189651956320c4698b1d134e26c258ac18d031605841d08ef91e06071c5b1853916be11e407b87750ee616d45f68e18934f) (ReplayFast.packedGroup 6 0x3d7634c8fe69ba708ac6e94ea79eba2d8a656ccad16c5379e34a8de69abf357c5ad4b23958e2c8a059c01f0165290e2108a42853f0a7414f4a55884a295201ac0b7006916d63a58ea681bb03dc2da40d581ba0352184c8e30611058e07b81629f8302bc7e0505d807e046c10380511661178e82e85e2993b3c1464e44a1893e12843454bdb97b62d7a800cb531be640045b65073823a047c6f9812d1ba2127c5d147f196b2195444187f085472d4c08d82a29b7b348468f8dbd0271406614e8293109537266e485e2990b128424f853c824740647c4410d96a6048c0864b8196b22c9c4418b8090ab220c42a4243950602841214b2196423212838c883092141be7008abe99733c1c65c5053a0a63dd2836cef91e01212604e86fe8bf321242fc4ad395a62d42835c00120d31a0c343853aa0cf2554301894ca0cb25ac547506395524186806896aa0bf28544b4489385ca224a82ecdcb1b91416e0aa866699f33c6c78b8ebd1d06384c7b58f811efa3e447c68a71143633e276ecb59164e195c4478b818e5e20220f3c1e717020792105c20b1b853b2e7658edca0af2d440228a4920ad416615a8ad6a0af03c41498ad68c1f384c307504d992e413282ac11f20a906865aa829303423f1a82acb5f082a374439b5053a06e3802828c66506ad2ee65dc85fd19c233ca827c239069541366e88ba29eff25ac0028f7f042d412e69081291a3d408e6908d1f204604e25d1cb5f16662e8c2284c1d93de284c4f5463f856e0a3a0ccc199183904b65af811d023e18fc345412b9a3e04ac09650498f1e251281bcacf1bc529a681b85e2894b3e247c588e7094e12945344dbd800a1baa36ccb5b08561b6405f85a296f7030c06280c702aa36f24e9cb5b13a62dec11880c6a08f010c7dc50459bee37e47f0c24f1fc129560cc8a54a0870af40854e099bc6380458a8e090e352b2e2f18acb04a737dc6fc871b04a6093c55d50419bee37e4129824f0cc940fe03c80eea07b21d47c0503b80921ae281cc95d071e178c806903795b22b2a5edc45317b6113281accd71b053a3675f8ec116e63a32819c8db1af5382667b896a863b0c7435c463f82b618fa6c7ca9d1b1d07865aa829303c1169e5ad8a330b4d2d2e76e8b4b1c1140c634b8281092107865aa804503c104d609a81369c37386c30a502f90be213a6d6cdad1b850d6e1ad834ca05b068458f502b85621d0a814c6451b49409e31a8d5c9d933b2476e5025808a1a7a811c57d0dd50d6e1ad834a86e70da41b98aa29c2f380470b502192e625aa80fcdf316a5407651389eaa03727d43f54e179d66385c2fc8e9ea033401c7c5501792d6375a56cc96b155122ae56c88aaa02b2ce47a58b44a0273a8475950119d923b74776500f8bfe1e8a806cda31b4a085c2bd87baa017385c2fc500992d6375c6f5435180860e241a84b8794e23512096c12d16d90d4e1aa8b8706a5233646685e2a00f1294253853ca00b220c69241f583ea325a801c95d194508165aa854f1ba2081414c81e2954b015405b8aa4a0030ab42e14a55845a3072377ca550ddd3ffe5b08727153a29fa7fec7130fd100d601d80349e431a6434a810f16a61a2c7908dfc9ff714ec504c65314112d0e5a18ad116893fe659c8b44874b2d5c31d83a50b75224e16e86c10c9a224a7fbc9bd18353fd65a88aa30b6e074c34548d191a22d4a7f9cafd15c53fc66fb881d1bf13fbe1418145123d32164458b2c868f0d1c35b4c3f96ae21c46428c3f0aa93fb607b88590b691b8e75f89611d811aee2f886e30d75033e067834c9fd71ca43824ca79666114c7358ca69fd32d543d687130ee935e64de8d78914b2d843928a9d11492a6e5aa87b10be21dba47cca9b11f13f9e344867d0f7e2d4a7efcd911fbd3f9650f89e8863b0c7435e4fe393f21ae27efcdcf1fbd3f8640e853c99f3160456c8cf89fbf25ac6aa80ba938327044f647bb8f761f0c2aa4147888a051a7eecdf71c013f6e2bd855497d72bf45ab43ef97d60fbc35e4fd98cda0e942aa4a07940e3652697c5631a5d2cd601b8b349faf2d0c5a24fd5862e1ada7dac60b14a117b634385ed0d713b5654d85549d1b25742aa4ddf942a27a2032cd1f1cfe019429e495b9032205c40a895b0aa933e640388ab19f12d965b288aa9ba3153c2a98b6c9b7728647754d6f91b220ea038c0711469017e306805e817736ec05d8e8c8b7f02ec6dd85be977736ec05d8d6e8c1f3ed43074b459daa2d122cecdbb01762eec2ce4849817636ec4244b999daa2e62460ced5118106b605d81ac968702ec6dd8b42956f02ec6dd8ab6908702ec6dd88429b9f02ec6e848cd817636ec4664dc9817636ec6e74dc7817636ec6e4461b8176186a083c0bb020d25ae6dd896a8eaf36ec05d875696eb36ec5ba400b9b76002c6e38dde900f3ed440348ab9f6a22aa76eced51db937166dd8dc49b8736ec6e14edf9daa3b7a7e9c2e10a5d3f466988942950f34c4360855509662662414c8e1150d1bbe41486ef0f1d2cd60278b349f9f10e43614c93902e324a086c09902190fbe1f7834c9f9b05542bf4fcb889e329e07b87008c7f114c6538275889e09d4229461d9b763b5405d861d168a3edc31f4d459f6a2d9c6a24fc98c160dbc6254abf957e17e27e3cb55008a3f165aa815503c313dc0f04df596a6287c6fa4fc183ae))))) (q (q (q (ReplayFast.packedGroup 6 0x393479189fb07d60fd47718a1513d6413472b88c1120e0b2c82a8299173a04ec4b58e91151e414c7a7900b1b863a7c7828eb31e363af47098bc1050a24145ab850509fa2bf42858ef30e6a08243848f7f1e9216f2142cde31fba3bb48309039210a3c0467a8d0b1ef23c5c30e8f811d062d1c321812c83c33c845aa8071034e2d7c20d84e316ae2d6408984c51c922d6c441908103c2300c5a841e1834e2d6c26284e31c92142c63189fb142a27ac39a828516c101c67908b5516be106c271850b0226133c4ec8909142a01c42d0908f16a201140f0908b13d62fec278834b21222d440228b5f083614148418ec5010201ec0778d8505320a6c111904c8b432d545af841b09c6044c2678909142a16845a889f913d501c67908b5516be106c2718113099e24244ec8a150a1632848478b51008a078484589eb17f60d2c8488b551e42044c5af84e30836133c4848ca1211e2d440228a1503c227ac5fd834b09e242245ab850521063b142e78c990d322d4c7bf8a03149216b40448733194e01c4715509196c223844b48c250e4a26ac3a8508f93f23d746ef4ca182262d545af84e30836133c4848a150b422d444fc89ea8b43044c5af841b1e422d5427189d9099e28545ac8cd112122d5c285804503c2422c84089eb17f60d2c2d08c250cc6324c65088d919c604543048d5aa11b41845a846258c4a2d6a845cb5f16aa056c229814103c94226117822d1d8907ce4fc882883c32d5402284e308362d6c0d38b9703c21a7c48481f2850b38f434d8beb11be28fc5208284a10f1a6405c89a68e132d5c40b87090fc942160b8869b13cd1e8e3e187a2a10708b458f508196b2220c72e420996a6182c51286d3134e2944104412b82563482643ca25190d41fe4708a251af540de55f90370bf141f630a8626a0f7182c1b746d391121d6462982090da51a163048684a0f3313c2674ff78c763fda83bcf170cb918fe05c863e9f772d4c4448a1f1f7541ce45d8eb69fcb3c6432e4f65845e280a72ecb590e46205c7b24cc98dba32943018ce297ff314c664496197fe204236cc6990db120a633e8fe48f771a6406386d99cba27a22f2ca8f20a50a1662982850a751686301896719c50a1630488830b41017e02e805e847f37f429e40079dda3b2475f8ec11d1e001c4b041f396b60a4c02281a709d6142c5cb8f0b065a0cac14285a30b4e1b6434c80b901620ad40f98b53143e182c6fa8e7313d235ac738836f12820d24355834b013a125c2aa85e50f7604cc3d180ed0e4a1c8c0538b6116b215ac11f463996c22c6441446198c3218e2830cb5b10be29aa827c72514fd185e5ad88830c2d1cd64418c2b1de61ca439a8603126a328436087c49de724147798fa8a0731a5450c8dbb13ce3cac5a84fdd9d2e3b247658ebf1d8240e459c4fbf96a63efc7384b15962a3f727b2c81117fe31f23dcce6120151bae69086eb1a3d1ede3db87b916dd35e66108d789953088c5b64625820e17f46858cf510be18921cdcec907362574760463f8526066c31f44f189e2413a3edc10712e51bee75b84bb9d9a370a22dcef9168d0e7604d8b3a87373aac74b8ec905563afc7608aa9071e418209dcd210276347a155cec91d962dcc59c871b1f4905365a9860b111e1f6a089cf2116aa2d8c25d84af022616445ad858709861304155839b1e56318c551804507d608e429f85370a8e2fac5d185d90d2a1a7434d8b53073a2d54826846305322e440a681e2873b05c45b0439b96c616445ad8b0316a104b67b68f7d1f2629c42c086210c0222ac50d8f8d1f1e21347b28b4c8227044c50a878c82272d8c2c88b55097612bc5ad907b02262d442608f2b0a22176434a8b530556161c280812d0d322d7c83c850b0986318c551804507d608145d18f1f03a62d845938a1511c23ffc4d48ca90cc60274001839b17120e741fe83fa82272d8c2c88b5516ae2d6c83d84c116a23cac83c8b610a161cbc37d845b16c612ec257859116b641ec83c84c116a2161c26182ab022628543c6445ba05e278c3ac845a9e4328543c6412da0e62d7a089c69b16aa3cac5b0850b154641dc5aa804515461a545a9869906c60d9c1c1812d1e4241f4089507796c21cbc5938a1511c227ac2b68a7f20ee111c514507d813a2e0222dcb61164e3a5422d853aa0f72c0c5ad507996c612ec28584af09861304155850909fa41e450a878ca0f316445ad8b0316aa2d4479585d90d36161c631804507d6413414c81e3043641dc50a89eaa0ef220c4828fa918a61ca43d4504da09a2d7a83acf071e3541c63ce888b0dde338a82acda304363692814c5671a093a761178e9c9eff046408e811b20a93bce6828e949de326f44d84e9d96b20af43564e098a6e3a742274b159bc62d647048f7f16293b7e8148da29c7f368c3dd8da4970f21d45af8f81109a3e445e78b868bff17fc3d24e1d818e28cc5a98dbb16a1367e2aa86c10ce91a3600980150d1924064808d9e96fb00440078e3e8c4f2df431345c18b82189a5bfcb7d16fd201e2e08b7e8c43201c3104619900e18625cccedf1731371676f8ef29b873b7c77845e18bc2371217ec2fd1b89185670e86149b5f36bc6e142058aa6081261fc66d187d2a1e5438b5c9f373e6c5b14b2b97462caa1d2c3a516b940be8388b5a9fcf40bc5ad46bb8d762d422f6c5ed16a1) (ReplayFast.packedGroup 6 0x11445af841b16ae083434b86771a9508361068b5f083614445d4445196a230e46a5420d8a222d7c270841b041a114429a84d688a341645a98f2101a62d7c2708aa3070606a45ab885d08363c7c345836511710e1e24d8385893e37ca106cb5710ba2d7c20d851109c239141068c8509ad083679080d316be138455183890706144420d8e45070e2d5c42e9059041a3c840698b5f09c22a8c1c283830a22106c722838716ae217482c8b5300b605cc15a8451036a0e141c4838316a6106c1fc835d167a398484b8f1f0a9e154c841809b1c422d62228c5c3023a1a2c78f8dd10b1a135a106c4d90b1a164456b82b508a20e145a9805b1ba242643328e95041a42545ed50999dea38845ac445196a6016c28884510a7a3bd47108b58a12f2d4c345853d012a2e2a228ce9508a2040c84ac0df04013c5678a844e9d2b050408082008e5b1b9c3964cbf997e3a5282ccb5f08361a545ab86771a9522e65a9805b117241642e150018e3a324a5b9c86516e530e63448c389a2305fc5ac46d794321b5a034c06904011afe52686be89bb23045ce438789ba0e1c551478396c2400468846d78dae1e0a846c19f182a0802433cbfd0a5d11de4338476980732ac3b74af59f7e2bd42fe47718f621dc25e2cafd1185034e19380d295eb25bc67a4a0595fa3372086cb53021a300a0d9c8650365034e3a680d28d032d840bf8da681a7034c5818b5083671a04425418f8366063a354c2bd0d51034e0698a0516323b845ab4a0581a628142108ff316ad28168468a0516a6034c5b08511165e2d5c57e8ee11a2e1d040af8b5f17921a2c57a8b5300b6144434c88c9013639845d44af58cee352a502cb610a222d7c2098bc516ae305c67c4477940a2bd20c7c18f08ed424e4718740a123067c7884b2f8366063c8484af595ea2cba848cb6102fe11ea846c0d316b22c747708b569f770ad45c54e95a0b2042a429c8650cf6214a069c32701a51c3e3da818a89cf287c7d489e082e706d456b40d381a6106c5af40d38e9a42345af8bc505d20bbc74a859116ae21746428ad7180e212c15a869b1f76139c0b9870f0fd21c340694fbb8b222d5c7108b589d2b2d443448a151d2514c634a8ffb08da2782117c69b1d2905ce7308d4a81a72d4c02d8ef50b0e163404d822f1716234408e811f0d163eec06981730a623d92387cb53013608bc5c5868b049e1c3a273ce2116ad034e5ac80d701a6139c0f6824d0e1d423e50c869515f542362888b5f178a135a298ca830e1e14c40a1811708a9344e5b08f79109a344a2c1c58316dd39860db8e60a11713b4269508396a637cc5b682ad171540062468493200141365ac82bd203921ee43d8ad6a0733e64538417582ea369a2f3c5e70a75409632989a89eb7067c7ad501d96b215ac7ffc17f150536765ac856b1b393f7642e884a9cbf397c8054fbf8c662be46d64fbb93ea268c80e4f4f91c626a277acb5302323bd2779c29d0b6d2f265b08175090e2f22383c7210e0d36062888d8111de39860d8852e9c13106c26b4cf990ba301a2f2cdcb1baa17945ab48fb947e23ea66ecae718622b8a659cb5302323ba2603c84b180e2b5a642c28119652e1642f8b738d12212a411ceab17262e1475f8ec116e63adc4ae88791046150e70086148257150c70441299a42347c0948e7f190a04aa37dc8790df5333630688c4980704a429e4aab8bfa2aaa285c50b16c501c60388c030a122d8a650cb5119ea337263cc0f71b0d300e5b18097180530867668b9898072d645b08b1b16ae2bf45734b7b9f4a2b3c5ab4b2596ae2adc5924b2d95663a5a592cacf1f492aae3198dac950b40945aa4a51883631d2501c41b1d890df6404837d101d274e05c8d2c935b2d6c11980c3175912c6555823104661cd21bec37d0961256e826829901e122464ac895a9023220c5a986950c1629447df8fba8f83220c14e8ad68f770b74510473596c61abc5cb46d99baa3982325c657135d188636087c10c21185e50b8b2511222cb2300c4891e7d01c6300807116c518065ac8b1d17d62b9a2d0c90917c912c654284b118f21552287cccd1ce113c605c86d88597192c40842858c421802102ceed1e0a2efc7808cf883df22dc5f84113935e30844d6409796be044c5aa841b09c601c40cf8bb1121207bc142811316aa01c40cf8f2116be142420d81ef14aa3b142718bb1121214441958b610a16011484588e1142a252c63389eb0c1a2fec1a5838f14a6025c83f8b53057a0812142d08f16a10816049868b118907be5aa807116be044c271841b17622424195832d033e2d5c0f78b5916be01c42848f2102262d54271841b176224245b085110a1e14040cf850b008a422c4708a15164e252c4f58bfb0696198c1c98fff040a2e8a0f7cb510c7a27e44148b5303de2d444fc86891bbd07be5ad89d30b460a74658867f0f762dec35c815503de01240f242098dce237a0f0cb5b10be1a2430b407196aa2d5c03881a7211a07845b088e116be2d542718b5715fa3c8403881a716b613142858c6306e627ec50a8969210907865aa8071034e2d5c8468b5502262d7c20d84e31e4201c40d384c51c92078477c8e971c1a35fc2d882fd1b9637646c88d9916ae2d6c31289731b5e37546f88ab51c3621e40058b77100e141c7558eb71706213428284fd15fa2b147cc8f6718c6)) (q (ReplayFast.packedGroup 6 0x4ac2a285370a8e161c2c68bdf005a41845a8890916b632645a986af012600c45fd8744806341845a8804516ba2bf45ad80310b5a02243518b51008a2d7c5d1847904da073c0ea80f1070a07a2018cb5116b63d9459d8d8516b2027408f88830de61962016cb5f02aa11e2014c08f121216448308b51025614dc5ad8bdf03e2023c25b89090b2241845a8812b0a8a14dc2c3858d17be18440148031066600b47908b5b20c228542e789ab03ea173c50a8b5102de236441d8957027e113c675814883eb34146298b5102de2d7c5d1813f089e33ac79880f7039e0a642e28b3103ea2d820f8c04507da343c64c8b5316a20fb45af8ba308f23c7c0e981550d16024c0f886ae843719bc34641f1811a36120a4cf31039e2cc2047c59120c22d440478a371c99023e2c8906116a204ac2a285370a7e151c5ad85870b1a2f7c5ae8f2b0bb21a6c0a48b5f08f20554297821b16b62d7457e847901ee33ec78f8ba316be1a545a9869920c22d443ac85c516c213bc241848b088a16b40398089011e19b43f28bcf053a000c4e58d8b192610345d381f0888b2d6c34a8b5316a23d9424d87c116b1086e7d4874483e316b4047866d0fca20e42aa84450b9906763378b3a829316445ad8b5d20c22d4479585d90d2a2d4c34d86990a6e151c2c3858d17be06ac0ce8b3517d605242c8906116a22d7479589050e8905266828c5316a2318c2758aa303e22bf40228b5f174611e478f8bcf03a603dc34585c516c2325c14c8ff50b7a029c04286a30e02086c0a488390b9a1ca43394beb9e422d725e7cb5f12b6138c5b0844f01ee171251bc59116b641845a8812b0a8a14dc5ef86111e4206ac47e8c9916a62d4405b8b3502de04fa308c5450a6e3c841f683cb1e86184209fcb5f1746138c0eb844f027e14f47a18bfb0e89256e5af84e30e6d1f7650a908521662d82379cb5109de3dfc4ad46a39c523f2a33ccf431495184604680750a5d04ae3088b570256151429b859120c22f3c5ef85910a6e15140958b570c221a8c5b0832b142a2cf44718e330cf22d745ad906116a239341f688fd0f8e2bec7a1883b13fa27c44a989550de6215c1dd877d0a7a1f744d946f38b222d6c0008bdf0a6e15140958b570c221a8c5b0832b142a2d748308b511c9a23f44d58c5307da0f2c2d68679167a238c41d8ad7146e222c3794bcf82de2d423eec57d12fd1bce07b86f28d470cac5ef85910a6e1514095861116b62d7450a8f290d463d0c5fd83ed11362d42351cb5f09c61a8c2ec8afb17f6292a384c53b0dce05c43ee90ae8d470004682869b148242c2308c12b05ce2d721cdc0b3049209445b6412b82560ba45af41cb90fa222c30841c99612390c14e8dfc82570cac0e4800109d62c642c88b5b02562d5c5a889db1e56290468285d88393005c00a85450a6e2f7c5b084eb0d5e2cf40e48461166507262a28b610cf216445ad8b0316a2005c00a8f210d5e3cac5ef90b319ea176434a8d0b16a6353c7ef8d911f3213ac77c85371c1a3c8c2c3858d09a6072c2a28679142a16445ad8b0316a2005c00a8f210d5e3cac45c8bdf21661d642ec869516a62cf4471804509d60d347a48e3315462fac29b892518221ca46688883146e275c20385cd15ae07245ab885710c21a8c3f2870919261884563856c83972d5c6f18b5919ea2d4434a905916a6353c6858017002a1abc02284eb069a0fac5518e4d158a3b8c74b85fd151a0bf40d68daf1bb6375c6f88ab51c3621e47ba900b1d3e29b46e18f051e36002c5bb88071d563adc5c188c1173a3af43308eb31ef22d846e5839b1dda3c0478b8e8310ea3e045e7812d0c862d1c5af8a37174613bc64b81cb1cae41546bf861ca16714246b050b1a15e03dc51b50af8e562ffa856c96508921552855c9e712f626ca854c29d10ba217c3488b54a14f207405944f587e213d2852c3bf078e03b2851cb630b222e5a6eecb5107da02921e6cb5d1bba0f32163cb5d015e37741634cf19baa36346f88cf0a14306043978a8291cb021405183cc8d7b2d4431e89f90d790b1e05780a707990b165b082c5058e050429e84a90af62392623c53b1a9a311a1eac2f307a9427e2c88ae6a13b17f45468d991b5a375c3ab905316ad35167c88a711a89426e5aa90998e9a346284bc84316f540de4219036a12b179430a508b9bc63722821cb530136410a0f3c1e716a9420e210841b15c941665a98d0b1a9e373a80fcb630826142426a4fad8c9218aa325ca190c95085e10b8af916a91b4604e86d1021533560a18101047907a60f48dfd1f5930be5a9805b185e2e342e14bad96322b82109c2130edd24fe4708a25128113d627a893e9407280c5b14b8796b60ac46728bac8b071a842c148f795b62b7447b48b98bb227ac29ac9051a09127e7bc8b8716c1126e5a886970d2a407c2db420d95fa0822069c327041a2d5c06984211fe5034e1068b57140a2d5c5af851101a619dc5d44451946a0c0c23f40d381a61a245a840d38d2e2d841068b5710ba2d7c069851109361a5c5b08b5710ba08345af851108a22d640bf8ee119aa1d045e48e531b4e238c1828e3116a6016c15e868b1dea043c4648a35211a289c04e809b000626c473086c121161d34238449b89c2391455183830d2a2d4c770857117921a2c45c835d0e8111461068b5715fa3b6a106cb5f0836) (q (ReplayFast.packedGroup 6 0xfac2c88b5b06821a245a88699095e1304261824b01be2d5c0048b550392063c2a285370a8e2f7c03a83450a7a2cd4297868d013638845ac43eb96a202442c8800916aa151429b853f0a8e0fb41e780a3015e0e165ad885d1cee21cc15a8240868b0bb40b781d716650d062c88b5b16ae00245aa885d16110b1e5ad8de716ad09b62708b5e849700245aa859116b62d5c6f38b5281bf14fc06f859100122d545ab8547022e390210ecb5f05e63c7a101cb1d0b222d6c7948a150ace01d41f28925135e236465b41ed96e62d6a0e4c1ed039107c63a38b5683db23644828b3713161d120e5cb0316b507260048b550b2207245458b5b0396212c42e8b56839720dc2ec898f131a1c020e4c18f00122d5429f85470b222d6c2c386890d2a1a6c6828b5116a631242b3870503022d5c42e8afd13b62b5c10d87ff0a5e2d645c881170fc629740b185ad049605ac152829f16a20fb401d8ab0831f16440c781cb031e07220e5ca6b16a107262c88b5b00122d543a682e7002e000400a8ad710961a7434d8bff0eee1dd43b980dd09da2fb41f686af0699063e0048b550b222dc45ad415d85d6113a004c00916ad05265ad8149153d054e3068940825b1a7434d812b8dce22bc29d4101814e0b1a071cb5104063054345802981223612004ca150b222d6c0a980e3142a16445ad812d117241845a88009008a13ac08088731e5200a417b812b0a8a14dc2a38bdf02ba28542c88b5b025a22e45fd906116a201140808873025614fc2a38699172a024c60f821d01da01d470585ad014e02c47278b9082bb05745fd8b51008a13ac0c78bfb16a213ac50a82f71a0a277446c8b3710762d7c0f689d715ba14841798d851492415c5ae85ad08721c043f3875d13ee2654360866301ee000c301896317ea36844a0832d027e2b1c29788151c4d063e60f832f18b2065c40d415d96c22d7c17782f316ba2bf40b885610d36313c0e4415396a62a7c459860b0da504b627581010b2241845a88b5b1e5200a417b853717be0b5c16d8f2f0eb22d4c8188ad7053a1c245b0812d17f62f0c5ae8f3b0b7a07b2096cb610eb240c45a884eb20ae07b2004c1010b2241840718b5b1e522854014853717be423c79087c711fa2bec4fe8b5316ba2fec4d5869900120b6c3ac8ad7053a1c245b0812c80131a6447e8b51142a0bdc6828e2f11b238b45b0883b15ba2b7c5af84e305e2275c3458d850b5a02447ab83bb001104b65a8853717be2d7c27182f113ae1a2c5ec815280131f9c3778ac70011040601481011e422d741798b5e8203164483082b516b63064441888916a605745a880e31e5200a409585450b0e16345ef8e9702020b5c09681f116c22c644708ac30dce23ca096c2d720c22d4402284eb16b622245a9809319ea17f45468d0b1a9e06b44418de316b20bf40058f291d560bdc7068f23031e2fec5e183eb06820cdc5ae8ee31e763afc7cc8afd158a16b42de81710fba24c47b2829916c23de46c885bf1372313c6e5843720b22aa47968dd91b5e13f45bb8d8d1eea395c4038e1b20163e945c988791d3e2a4459c88c114da0aac5a28dc31dda2d245cf8f071e3a3c5c75e8e830cc221d45df8f81025a190c77c8b46831f2d6c60c906105ee292407a884b0b5a2d7c1798b5d1e762bf44fb89dd132a10e40e586c1157a180c13641018b2241845a8812b16b622245a982b51832220c0ae809316b2222c43e80e31e52285401482f70a8a14dc5ef88b917f6063c2d6834517be16445ad8537005241844448b5309d62d4429f854716be0bbc345815b08aa04040a18d3e868b29244258d0513ba236441d8b370a422d7c56e82f3132a10e45ae89bb0d8227dc52f426d92c6338a0f8c4eb005214dc5ef81ed96be275c177868a831f2fec5a8804509d6024c7b28d8501de15d4357855f1c0e406434d817113ae2d820aecb5916a228542c88b5b0a7e151c2b380751172046404c8bfb04822a0c05380b11b0a218c64240e38052038c5ae82f316bd054e345812b00ea14f40498f3081c72f7c2c8802904da2d4c83081f10256151429b853f0a8e161c2c680e316c2141c0f681530b2207b42a3853f025600a40f88bdf04da038c5b0850716a60bdc2a28537031e06045ad869915fa04fc0ae81771eca16b40468993064e0e120aecb59163a220c5af880909c602744eb868d167616b44c98bf117f601140ae418f989e2ea45af4153831e11f434c8507081a04fc0098afd008a054c5af834505ee28d41798a2f0ae9054e02284eb027e2d7c4eb8a351f46120c345866500a60fac0a98b30881b313c2758be2870b19945fa41ed8b22151c29f812b005207c45ef826d01c62d842838b5316b615145848e43064e0a7479084eb008a39d4248902f056a2d641c280b5027e3d94356809b02ee2e2c06b81ec870b2d64095853f0a8e313c0fa843d00ea02c413cc0991505038e5ad8b1913b62d7c5208a3f1a0a138c5a982f716b6011417982ef0392313c62c8e3d016a0ad45ac809b17162a0c12080e30d150726584829d1c862bf48308fc70392024c34585bd04f2206a136cb5b0d2a28647978a9f0b322e6c4848e750a0e2d8458c8b5f05e62d7429889da83eb2bfc43341f18b2241845a841d58a220c9c6b041498eba134a09fc0951975023e5af84e300633d1c5af4029811e164401484cb096e) (ReplayFast.packedGroup 6 0xbdc29f854716b62d5c2dd885d02a22074380870d025604b408a8a8b013a05720d7cb6116ae217457e870101ee0e642978093027d067623c80f702bf2d5c42e81f081530bdc2c88b5b002e2d745ef800916aa2c0c5a88aa5006e151429f80750a5e1584054815f16062d445408b5682bf2d5c42e81510e021c3409540a996b62d745818b5105ee02a45ad8b5d16062d445af82ef02ea010417b815f15022d5a0afcb510236000c0498b5d13262fec078829d08721b02054c99515022d5a01bc59116b6005c5ae8bdf00122d545818b51154a14dc29f80370b5a02a403a815f006e16b42c8801716ba00245aa85370159057e297856116ae2174399815115fa2d7c21c80f70e1a11e417b81af132a04ac4ea89d104ae05d2056c00116b62d5c06f885d1a0a1c340f840378b222d6c00b8b5d00122d545818b510a8a14dc2a38037015a037c2c8803716b6005c5ae8b0316a22a9429f85470a5e159c03a80af01463aa45d3415d8fde2e9a06fc00116b62d5c42e815115fa269429d81c301ee03565af82e908f102b605a80ac806f005c5ae803715fa2d5a01bc5470a8a005c5ae8bdf00122d542c88b5b0d3202b434d869d16062d44552853f006e1a645a88119015e028c2db8ba7053a39da01bc07502e22d8450a852f01aa00dc82640d5813a1bf44df8b61135e1f14284909280b3016459e40ad9676067404e89bf096d00de01b805985d22d7a01bc52f0d5e2cf447189bf1249005e0048b550a8a14dc29f85470b222d6c2c68bdf04962b7400b869d0d121a6434a869b0dce2d445b083ed01fe2d7c7d3821d1caa0bcc27083d507963d5c05780ad07b2028c0698ba717120fec1018144802f092c56e800916aa14dc2c88b5b01fe037c03a80d507da2a941258adf0a8a14dc5ef80170ac214bc35782e7167a0f2c4718a152155005e06f8075002e03541f6824b0a6e2f7c01b805900122d542c8815116ad01663738b6116be087427080591eae0cac0208574828b0ff40b5816281ff063c07b8fa681bf03541f685450a6e051406a8091154a092c56f85450a7e151c5ef85d912f6037c05780a3174e1a34101832f142a14bc4d980ff16bd05167a182f316bd03fe4718c2281bf0fb42a2853707aa2d7a06acb510b2200245aa8b5b10ca29aa02cc4e11cc500de2c885370a8a00245aa824b17be072c01b8b5b16e61d5461c86e713222d845af846d0a120bcc27089e309a62fec3578f4300e900de5ad886515ba15844c88b5f1f4e11b407b89e302b216b43804017802e285457d401796ae16445ad80170a8a1a245a8808d1eca2d642a386990b72027410d813f0d3a15840048b550a6e14fc2c3858d17be00dc2c88b5b0a8e005c3448b51043615140468f650ac21a642dc809d027e00245aa853f17be03dc06f8add01ee2d6442e805914b900de06a869d16b22d7c04e86e701fe289c4d4803711c63bec40540ff8d3a1b9c5b0850916b22d7c04e868916a21a5434c814516c2047c07f811b0f0636a20a2c059101a202c15a81810b86394c028817481ab0514608870d0fb214ec4058181142a1c0c4d488e31b69016634e86e716be285401bcb6113521c744718c931b72271a00bc00916aa16445ad803700b21a74344869b01aa2d5c2b3859116b634140e48017001e14fc5ef815d01ee037c0588a3f1b4e2d7c221861082bb16445ad869b0d3a151c5ef814f07322d645b086e704121f7c0a240d596ae217406a80f701be2b7438040d580ea06c42a38bdf073215fc5b080d50dce276c1f54059942a2bea01bc00916aa14dc29f859116b62f7c0af85ad16e2092c39f8add012216ec0c78b5701ee1c340a8858502ba2d7c5ad874d161221cc642869b1a0a1e7c37389a3000241c45b08bc90a5e2bfc6d4803700b107265ad8b510d1227fc2ec415f898216440048b5516b61d340f68b510a8a14dc29f85470b0e16345ef88fd193207ec0af8adf142a3ca42e789ab0d321b9c5b08b5f088a14bc02a81c916b20af477f8a0b1b3a238c0a181fc82bf16440048b5516b61d340f681fb0982151429b853f0a8e2f7c0e48b59057a23f45a887c70b9e0fb412c83cb05ee057c50a88fd1586238458c812d20ce28f42da897e82bf2d8477f8a0b1b3a40740af8143014210da0fec48b079907ee0048b550a7e151c2c8850903f607f45b081c915060274261ca151055130650a878c82eb2d8429e8a3502e911165ae82eb07da0f2a1e6c86911890d0647e8a150f8e23646448b36858f28543bd426d9e323a0a125c1450a6e03dc7d3415d96be12e40ae8e60839338845ab419396b20af4674418f8b5a2dc4380414581be14dc7d340df8b222d6c06f8b5100122d545b9868906822f7c136832f1c89037e2c8800916aa2d6c5ab885d14d60f3406f8bdf0a7e14dc2a2800916aa07245ab859116b6092c1a081930a7a000c345818f00ea024c0b1816b054a0b1c42e858707da0104725826d01e216b4399829f0e022cfc29786af028a2b6c73190990889064e176816f03260f7c0eb847f163228f225bca15135d111629e868b009e170c4628a27013a26bc38e87ce886f3d941e783cb0a5e06bc29e80370ae90d761ae8b30879b14dc2a281c9049610dc05780a7079910de0048b550b222d5c29f8547068910365fd85d8868b2d6c42e8e7717d20e121a0c59103922d5c5ad83410d12)))) (q (q (ReplayFast.packedGroup 6 0x79c24280e2870b04645ec4213840e084a1a5c2b119ca0a0a1a2c0af0146091a182c04106950936345824d1be50c0634a82e7943e2782170cb5509d62a12166cb5b0b46031c65842ad96c606c421a84cc854b2d8c270841b176109e6769852e84ef02347b24259942a2c644708cd284af13847cf424f860a0b82125cb6309d631645ee421b893212fc4a14209921220a2101cf07174a3a445df8bd5050a2d945388f911f02384c75e906d1e3907f65b184ed099d07ee5ab8b5d15fa2d44638863d1b7e1a1c3418d9483db2d6c33d8f52839736b457c820a8393069c3ae8b5a835f39242674195886610d42a485a6831b36445aa8d7d15f240820bdc4fd0a0a37ca0b5c9c5139a2dba0aec389208d03fe16a82cf05a6063206fc50b1ebd02b63a780a1915214ea03acac31ee1004658d8ae4801300245aa859116b600445a986951c862d5a02ecac51dc9005e5b084510a7900462c8800916aa00447218b56802316445ad869b00122d543a68011002e17147d4812d00ba1a740b889870e89005e02e801700222b0c2c88b5b0d3a1a6c373800916aa1d3429b80f700ea1c1c3958d71142a238458c86c1136501d613b812c80bb16445ad869d0d360044373824b16b900460088b5d0b222d6c3448b5100122d5429b83ed16ae01741258add01fd01762c8800916aa38845ac8b5b00ba01d45ae8b610d122d442a285370a7e151c5ef83cb014210dc0bb8b91028611f4257817a81430bac5af405d96ba16445ad868916a200245aa85450a6e14fc2a38091079e02bc051838516ad00465b0859116b61a245a8869900122d542a285370a7e151c008813f16ae21747108873068a20745ac82b501422a0c3f4817d01ee1c4c06a81950a5d00462c88e0d001235f400b8d9116aa2be45ad868919ea1a546858b511a9e2eec01b8f211d2e3a7c5ef85370a8a16c417e8d991b5a376c6eb8df1156a386c45d8a6d00162ddc3138eb917062e645b080df00ea151c29f80ad02ba2d646f185e3152228545628f790d323c8c5af8f6709c221340bd819d023601742c88b5b0d122d445ef853716c22d7c27085470a7e00245aa80170d2a01d40ae817b033a046c5ac8a150d32004401d8195009e043c0d7857516ae16b4389815e80bb01042978e471c320ba4771805d1b86043c5cf8f99035e3a445df816a835f1eb434a86990e9a2fec5fb88b90e3e16d42e68adf056a0f3449989350f4d06765af853d05de1cda0cacf7916c22d7c4268f671e462b142c88e0d001235f42d882fd16aa005c57c8d911b3236b46ed8b5b0d122d446a78cf50d2a342c5dd8dd71be22ad470d803711763c8474b8e9f14da002c5bb86271d722e0c5cc80df0076391c7718dc3173e3a445df8bdf0a8e14fc29b84e102f6378c2f18a911f3205aa0bdcb5f16b2121c0bb8455022e2e420b5cb6116be21347b38f791b063b247768f071e363af47098f811f2229c42c082851156286c6898f6b1d063c5c77c8f0082bb38845ab40ad96b61a245a880ad16b238845ab40ad96b6026c7b28b570d1a0e142d6885d15fa057c21c85bb01ee093c05640df8b222d6c3448b510d3200245aa85450a6e14fc2a38bdf16ae217457e8e2110e62d6415a80df056a2d6409f80990d5e1b1454140df80ea1abc04d86ad1eca1a340bb85ad0e6610e407b80ad88f2368417b80030d822652054cb510082046c0784059a0a62d5a01bd09d2015005e2c88b5b002e2d740048b5516062d442a28537154a02a42d6803700b22d640568f6501be14ba08aca151249016600b8b5d00122d542c8803716b63aa43a98fdd16ad00de2c88b5b002e2d745ef8b0316a22a942a2853f0a8e1a6408a813f00b2238c01b4059806e23845b08db502f6016201bc0a90b5a16445ad801716ba00245aa8b030d322d4408a81190b6e0a7401b8a15163a24944d4898312f2304445c84070ea62b5c3f78a5c822b16445ad80370d361a6434e80a90b5a005c5ae8bdf00122d545818b51154a151429f85470b0e163403a815d056a04544718a15163a24944d48b5f130625e404e820911722cec5b087530a5e0c0456b8175053a05aa08acbdf0b2216342c385470a7e15140048b55002e2d74054803700ea057415682b516b61a6c34c869d0b5a2c0c5a88aa516be04545a8800916aa14fc2c88b5b0b0e16345ef88e111b22d844e38c49026e3bcc56b416b823616da0aecb5b0b5a2c0c0ae88e311c22d844e38b5f0906120424d829d1ced057634d86990d3a2c0c5a88aa5022a1a6c34a86990d3a16b45528a15163a26cc4d48b5f130602741048b3b16c214bc180817502360144462411596be2c7450a85ad136626a44c18979013a08243a28b3b16c224247e940598a5e1abc02c40378b222d6c05485ad006e005c5ae8bdf00122c0c5a88aa50a8a14dc2c3858d16b23d94056852f000203545ad8b031a0a159c5a88b591eca1abc552852f01ee2d6c34a869916aa034c5af84e105d22ccc59e8f1f032a1a2c2db829d16ae058c3f4816d02d6429c1ff82a50a7a0a7c02882cd07f6043a056cb59057a14fc2a3807502f209e2054c591002e2d740048b550a6e02b42c88b5b002e2d740048b550a6e06742c88b5b002e2d740048b5516062d4455285450a8e02a40d7859116b6005c5ae8b0316a200dc2a2811515022d5a08ac591002e2d740048b550152) (q (ReplayFast.packedGroup 6 0x18fc3448b5086271a6c34e86e717590c4648488fd061f13ac022819685ff26545a785ad01dd061e5b0856b082a39a2071c5871b05036606c82d3059e396a06dc40112e10366071890711c2285416a82d30d321a746a6830f06262d6c5a980db16c603645d98591030e2d6c5b1859117662fec34c88e1142a2c645738ae105fe0c9c561894085ff2d8c5af84e10842238417f8b5f0842238458c831116c610845af825706d22ea2188cb5d1752352c4bb838106fe315c30889b485ff0c4460b418796b2130c1588b5f064610841a78ac31281036648380e3061e036c5fd8b6311c228545618969129a0c9c1c580d916b2061c4fb8b5d05fd0d3e0858ba886472c6457042ab9d920aac4ae8ebe8623142c4a042ff84ae2d7a06cc0e316c6238450a84c3062203620c3cb6316460bfa06dc9070e89036616982d51a9a2d4c34e8b5b05621a1c5a8830f0d32241c2ac8ac312d225341c58b8b02162d6c5518c17030e339414480db01b20d3a188c4e116bd042e1c0810a85ff0b4c16a8d4d16a61a745ad868716a20c4c187890711c2285458c8ac3129a250419382ff18ae1cbc43f82b50f4e274c2938b5506222994655895f12da17445af42ff8d3a2d6c18781b518ce13446f441fd811a020c09ec3ed0dd1038e5618a1516c607f45ac890b1e52243448388e1059e0b4c17f8e5b13d60c3c5fd89fd13e227d44a68b5d070e185c5ac872f06462d445ac8b5b017228543cb895316a2238458c878110fe2dbc18886dd027a2a643a4889f01ee038c3898b56870f2854470894d129e254c4f589f516ba27f45ad8b5101722c6462b8b230e5e21fc3d383110dba32ac2be844716aa2a2444f82931eaa219c210802116be30f41ff4323929e25546cd8b568623193c41389b485ff241c18985ce83fb2d8c794890b121a2d440fe8ac316b60ac405c890711c2285416782d31ad22d542f782ff17661d0c72d89eb053a0c3c189894d1232228c12c86dc85ff24345a88f2912162d6c05c81fd056235a45aa85ef16ae2b0c48388e1142a10ac14481a9053a18247f4894d04b21b720fec90b1e522d6c15884c3121a2d4405c89071632156416782d319ca08ac5ab8b5f16c607f42c5858f0d26396c770830f16ba2b0c17588e1142a2c644a6894112ae2e2c12c8a3d0dba15f434582ff064507f67948b5b16c6242c158890711c2285405c89d316aa2b0c1c38ac31e52242c5ad82b116c6274c05c855904522d7c57984c3120e238450a829d04be07f414e8b550bde3ca45ad8b630ab2339448388e1142a0cc44a5894106220c3c77e89191146096436e41fd91e207f42cd8b550bde2d8c4518313062212522cdc59b04b21b722cdc94d12961834303810a870f0a1c0d481b50c12253453282590db90c8e2cd8387064524364ff86871df9042e1bf810a9217241c3498b5291e73a0c22dc45b1e3122fe2108c7716bd12564708941104212543928b551c72108463a8b5e915f193c4de8b1d1af23ad2434cb5f082a0ffa433c9e11cb227ac34c8bfb00510ffe5af853d146a0ffa432c18102fe2022431c6af0549214e5b18509084e135241bc0d316a91c2e3058ac30e15207615e805b0401206e5af84e30ff900a65a8868b005214f2407c02116c205fc5978e531a2e39ac4ad47ff99322d6a3f7c0490d651f961968c268c8f18bc323862a8fc7067c69c446d8bfa11b23efcbbb01762d523eec505192d15c62b88b2916c11f466d982f706991f3e5aa803d1bf91f065ae82dd05ca1b044ca478d85ea0b946a786eb16a51e0e20d8b5e8ef718343058c910215130e04e84c28d8b024c06386c516a11dde14e885f123d17862f08da305fa16c46bf8d7d176a36920dfcb55035206fa2fbcb5d16a20fb4506404b96aa17dc02544378f3e10da3b9c90b117e2434601475f9346311a3aad03716ad1b9616990ae821b1b9408647478f822d6a2fcc73f0bf10fbe1f78b5086970d2c5ad473f9b8e4272396c2d30e5900de6e38036836706cc5ad47339b022d8a369c6d316a5126624c820a8e3b42cc5b147098a124242381ccf916b51bce5b98b5a8da3214c5ad46c5970a2d6a342c75b0d091a8e7fb8b5c8d1b2b04590466f910a3a2a28bc50b0a2d0c967368b5884ef0e8c13b424f864a093a32cc7590b8904fe05a813e89eb0a6c27a41d583aa2d8a316cb5912c2203a308c2b50da111de55c84768c1f301c5ad45b586662ff21fec3fd1e1916667df820a8b1b007400c82168b0f008c00f821683ef06040fb87a68aff39ac57e864116ba2f5c7c3455f96be3d9c30743b9857a0ee461a4549947e2d822a3cac3159a2d8229fcb51023202246c245379d4a2d6a23dc04308f514c66098b5e89df18b47d644c196c623bc5d784d680d7138403544b789c2305a257c65d1e2e3c645628ee5168d126e5b184e11f3512665468b631f7e072c6be8d991b2214447ad447b8712310a23cc57d161511b67ef818c88a32c644d9444592123cdc5d8444396b631247ee443f96c211fc5d5847a886f21f43ce9048815f1f443b740a7814e021411e40a3815e028c11e43ff85e22e8a1fecf0f1d02326a1f5c8d30ebe250c4ae8354879f067c5aa416f96be16b40488a35194d04de221815b087e05bc7a18dec826b04dc09a812f14690e660e881cf01dd079e5af8413192e1de2071cb55033e2d7c20984e30ef2) (ReplayFast.packedGroup 6 0x2e0c5c78fb71d6d2a763058ac30eb2314c54cca1f11b63ea44a04a8b95862ef24b9c5fd12e51b7e32b8a250dbd2a163448fe695032d8c27584d294db2c54805452b9b3236b2294c52b0a2614a45b74a63820e17f4685867d19e9297e5a8804507da377456a4a4786562cf251bce3516b523be28588ee945f220c62e4a0d865a38da17fcb5d126227ec17f49fd8aaa1b744b3825690d30084011801d16be155c434438781e2065c1c349d5882a3a6a4e8cb1915d5272e7f18b50854f0a9c1598b6c938f041c2fe89a59a1622c467a49938e9a1d747888b5493171a0421f82fb0302262a4c8c1ab1e2107a607880a503d1262e28587a0930f21144f049839a0a173a4bdca1511b226a24b8c9f91bbd20264478657101125b66f78e0492c71c8c71143a99a060ea24b0c6311ab9257e48483271af525765fd89e68e170c9c75346d396a62864444907f0a1e182c48389050ca61b4c385853a910b27fc77e431b8636252a36bcb53110a195c36b48ad942a22b24adcac519b125564428d1c8e933c341ed8f0e84fb00945af415988422eb43a440819b961d5203bcf85046d009613e84210d2e009405e808100ee030c5a88b53143236ec4f38b5d02660562012c27d12aa09f434b8a191736423c4f3890917f600945b1495596a603145798b62804b107420f8af31c3a00946ff8b5c929f3e146de49359f0a2aec38d493396c2114c599427d84fa242434b85ce924b142c26a41339cd6155c57140ed8266024407647ef87da011460944d989c2144426c43e196ba156c1f083c887df1fbc1f740cf87da033a140c6e7064509f6140827d12151e4e47e87928bf31f7c6e58aa90bfa16642f28b57157e17e47f8871b000a085a486ced116ad242e7618b62893f3be45628f011e363c5c75e8e830cc2127a245c48b091a124c6f948ff96a6222434a850e91e33ea450a89408d0b14ec47f86848c8b36946d18df71bf23fc4419864491df130466088ee913f06d461c8b5a8b6714f460a803f0d3d0dbe1b785b30692155243fcc8f1fd521060048852901f05dc23e47e7892a3e923e7cbad16c11d2661b8b608e7b1c745b042ab9d663b241558ec08dd30c9c75744959fe21252349c69316b51b664848c988d27296454f46139f022f046a2460789c21cf22f7c1070bfa34245528cf2807b2d5401e87cf15aa078a2e2cb6109fa120421f45b988fa15c4570459f8ffa094401080288b371a5c4f0452d920a0b1a293c1ab065a34d227acb63034e151a250cb6309c2382224acacf0e362d640018f850a7901d651288e119a626a436e865311fe01d2229ca9d209d10665b18aff18d51006306805712590fa632789bd136909ae2708b6280df01bc0e98a6304d5027e04f80ab815608f21d4c7cb1fb6085a1ccc5a30a990e1e0528aed18850e062508df2869f2d5c6e586d884d709ac6544295852a167a199c53b11b2184a178cb590e52220c649862c85732d7c0aa841908a50aa65a881191ef508de585800307f906465ab8afd0c7a1f9a09fc6c111a6045201ccb5f05e21214653402d805a04fc5ac8b1d00722d841a786950d122b845a98b511db610841498e6b10360ffc0488690827f00e41a788410d2e1a543448b5316a20fb45a88b61034e2d7c27184130ffa00a401082f1090a09440b787790aba156c6c2839902f6135421f858f032214b46f9402d8d1200b45a88dd30d2a2d4a016c03916c2109c2c8834f0d2e069c5af881b09c6155c12880210d122d4414984f5005a356434a833106662d4c2d18029051e0fa415c82a919ce079c79f8155075204fc0fa402d96be164404a8845108e069c2a38ced00722d842138b5f0aae0d3c27182510af6069c2c8854705261a5c3448a150b42332401640398072164434d869d09a100e61c382930d2e1254344802d00720fcc3e3403996be100424a841b09c6069c01c82311f9a05540c0877908d238e201cc697070e0a4c24a8689005a2d7c20084e3069e210442381a70a4e0bdc1758b57046e156401c83810d3638ba11bc6670a5e168c2dc828f1456027411b8b808a4f2d7c20d855709c62c642278ba316ae03dc32c85270072199c4ed81368a4f2d7c20d869701de02940b790070e72237468244d18dce2eb2016cb5f0aae138c1f6804505e600b43f2866a892b2eb4200ca3f148234121c3c68916a10e0639585c50e2e31e21a7c6890d2e2d441498ceb1e610c4e5798d2a82231b7441d4095834e0c4c5b08b5f09c6044480f408b8116025459d42518ffa0ffa124ce6b0aae3b6a088c11116b216441248b1d1f7909265ae831316c22d7c20984e30ffa099c34b86890d2a2d4c7aa859102222d6438489091db639ac1ff8021142a219a123c5711879044618981a7022209ec5af8b6109c6407a0ecc4e3203d04461898b61034e2d7c271901f06262d845af8413055e14240d386950d122d4c5a8837f101e1a245a8826716be138c0d383810d122d4434a8b530d2e007c1c386890d2a1a5c5a9809906260d3c5af826716ae163c2c58b61082605fc1578ee1048e09245a98b51023e04440ec8a46849315c412882491989091e2c882470ae23b845ab438796ba0fb40144381982a14f40ad804503d50dfe1038051023600fc3b28b30869f1a5c0d3859118023d745a843138d2a2d7c189834f046608c42c881a714050d3e189859116a6))) (q (ReplayFast.packedGroup 6 0x1c445ae83ed1b9614c43538b5f09c2383c05c89c711fa2a3417e85d31bb2170470d875319e2166456d8d7d05262bb41148af30e222d745af8323026630145b080a90b3d1a9e70781971d2e2a946c889c70bc22a342e98dd915b619be56685c08a63099c0cb8e9716c616443888b5d16be30cc17983ed09c202e45d6815916c23c5447e8e51070a02a47ab40bb8176065c74b820b14c6041c6db8d0a817702ec7078d7f0b620bf42fb8ddb0b82386c6e58cf08623376c6c640bb832e3a5c7188d0b1a9e065c74b88ad1afe16c417e8107041617dc5aa8cf5017617943f1907c832f065c5aa8d7f0b620bf41888b571162201c7078b7f032e35fc2d882fd1b963764678820b020e342c2fe8cf50cf6220c3378b4f0eb614c2188cb591bc61c144038b7f1c1e38345ab83111afe16c417e8dcb1bb10c466c68def0416381408385fd1f0a3fc43228d0b19ea36b444486a70cf636646c8819b16c613ac2d985cb0eb61d64188867d143e2572188ca1f06222aec53c48b1832e35fc2d882fd00162ddc6e58dd88a63287c4958a78832f23dc17e8a8d020e17f46858cf512de23dc17e8a8d020e342405c85b11afa0a4c2f08d9116ae24547078aed100e065c0838d0b143e17f467a80fd0cfa2d5c6e58acf16ea2de46f08227045224ac53c874b164222a42108b6112c22d8a0cbc2fd151a17f467a81071a16287c33e8e8916ba257445885b11afa01145ac8de3044e08a45ab8dcb16ea2de40cb8abb121214c20cbc2fd151a041c68585fd19ea19f450f895d116203f453c88a916c22d8c17e8a8d020e34242f08d91056e16c46be819b008a13ac357837f032e41124b0c6af0e3924ae2fe8cf5020e2584685491585fa2a340838de71a1523de0058dcb1bb22ddc4038b7f19e2383c5ab88f71c1e2d5c6f38d0a91ef041c5468599039635f46f385df19ea28545818b5d0d12279448a88f716c5245634489e091ef01144848e4716bd23be0838a8c908721742cc8d7d0e9a025442a47e39bb6375c7d9475396b23784567896c8e67046404880f88e573fc42c68d0312691c8642e8a2f11522c6c682812d147e2b82383c2ef15451c160058b771b963762372cec719e917de0058ddb16ed177e5a98d0b1a9e06b22e9c00b16ee372c6ec45c39bc22d640058b7916ee2b3c6e68dd88af32d8420983028abf238422843cf81a60f3a29ac7591559144e5ab863d03e112d64218b7a88ab3d9c5cf8e911cf6157a0c5c18b16a90bb620982ed0d4904b6096868916a110c65618d7085db10c431c42bb8e5638e20fac3151fa904f63a6875d18ea2d52096cb6316322d7c20d82bb027a3ca434d868904b2285451e812d117212d44ba8b5d0aae25d428982f716ae05c457b82ed0bbe17dc2bc8a0e827b2d7c5b184e30576106c4708009027a2c6434a869b0d3a285451e8d050a6a04b45a986e700020bdc6278925176a05c44be808f16ba14bc0fa83ed0fca252c48a87c688831c941ca42bb96c62d7c20d88e1027a2c6434b82d705b6290434a8a15176a110420d8009088a1d142b38a15147a2ad404e841b0012111416982d702e225dc35782ba88832b0c62986e50e5638e407b8d370912110451484551ae2352215dc2d305ae05c420d88e10012170c561839505762d543a9873316a6016c5ae816918460ddc5b88cbe872b0c6c1ca45c39482106c00487210b8606e4477892b0ba5170e3908a4108360024383870516aa110427187e311ed0f362e18a2707992ed673589d096f72dec8454baf85e638da4edcb5d0fde2dc45aa48df96a6016c821413d827a2d7434e8b190ac21b9c4ed8b56827b158434e86e70d2a2d4c13b8b5911be023400680130cce04f45ab4bab89122cca4e1cb491385013e5a9853d0d16013c08748a180122812436c86d11412e9e5a980b905623bd25d1c90913d10bb65aa8cab0e9a217468c85550be61cc43b780f709da113a11fcb5505da13ac11f4b95808e01143b6494f9f4a3724640894e88b73b945a4845a86370c6c4a04b9191fa332233ac63b103226f433a480990122d625a5cb4b1d912e3e34c8689050521fe29d870d10fd2e2600484270a992ce67648ecb1f6e2ce25c2c3f5053613e25c1c46508ad2e06115906116ad2dce3f78b54969f1d647454b4596b2223c39485aa8ca32d4c34786510a1d25fe4bf80031a652cf636e86ed1586180c62048e9943e23a259dc2fd0bc216c45468d91177235f2487c90f123a25124f3c32d16fa00ec6ba860d069a279c1ab4b3795e631d2569cb510d122b4a59ac71118623b8258fcce5163e14ba476c8ed181e35c2598c29d10ba0a22597cd211a3e39fc7378f4a96532d7c17984e108263c5439b86651f392c8e34b827d09212c863948716962b0be467745a98562141c1fc856f0b5102ae5a98ee9013202aa1cecce5073907065b183270381184e709861294732d642b58a388d4f1a9c6bf887116ad1b7e305888f0dbd2bb60cd828c93cf255c4a246b5834e0a1a353c5990bfa33cc35a86a71432279a56dcd9115f214aa566ccf11c352b066e58cf0888f111c21887a682933c240a447c5813a1f1255fc4fd0a0a2db24efcb5f0826277a55dca1f1b5521ae4ff899c88db11b4554485b90b621ac5b7447988f20ff22dfcd0b16a62d446a785be92d323845618968956b23845f0430396c20c0c242843e953f) (q (ReplayFast.packedGroup 6 0xe7233acb3716c519be16d8a988c7f2d645b08cd5101d136619384d88c4b218c5b143339f520cca2bfc57f16bd17de39f87548a6b14d45ad42bb94820aea2f7ca5116c5177e3858b628ba72a145ad45c38d1e191a2e0c84116c516fe3748b62870b0e145a8413f85f204fa229c45316c1166671c8b608a93274c5ad45319d322d4224cc64f0ce90d3e50c9024867f1c245b1433b85be2c52105c929124e1db20e5ce0d0bfa2a3417e8b531a16177c6a781cb0bee082c2e08e1b0fc61f7c7108d7e83df2d743a781ef0a750c465a98d0b1a9e1d5a125c8fd1ac5082e2fb8310832f06d433840bb80222d82059c0a30165016602c906100b22d6c05d874d0c4a2a3417e8e0d19ea1c0c71085df0e0a072c18840bb80b238346bf85b105fa002c6e58dd916ee170470d8cf1041617f48308cf480b30164684810701762d4c54682fd0b86372c6ec87530c4e386c30a8e0f069e379c10540bb832e3a5c02c8b5301761a646db41ff96ee19ba05dcb63049616445d9853100b234240838a8d05fa002c5a981971d2e0cec70780bb008a0a4c38881ff00b234240838b63032e3a5c298824b067602ec14980450b222d4c3888b5d07da0cfc052867d1b6d0cfe5b180591a12041c0cb8e970a62092c19d80bb09d60a4c0228bb3067e126402c81971d2e2d8c684810704960cec05d84eb05262ecc0228dfd0046383c54682fd182a2b6c2fb8ddb0b82386c6e58cf0893307ac0ad8b5e83ff2d741f688fd143e1ef455d8cf5014a03c43348dcb1bb22ddc2e08e1b19e2082c0e5874f15b606b46ab8d21044e316c37886af126a38146f78de310fe0004819882519ca2d840ff899116bd0cfe2c8871116ba0fb419380bb09d60114332835705e62d7a19dce3116a508fe052806d047e4142125cb6300b234240838b53032e3a5c24c860b143e092c02c8b530932287c0cb8e970c163424083827d0a920cec5af424b867e379c34a8b550b32222434a8ac316c21b641254599921e1e4a2a4c8fd09e112665b180591a12041c54682fd064e12642fb8ddb0a9209f470785c11c36372c678454980b234240838b530a9201645b18b53032e3a5c14981a71c620a1a2a4cb551bce02ea188c5c10622386a298c0591a12041c5a985310a92379c7078549151a166405d453180b22d4c0cb8e971c6201646848107151a0bf470785bf00b22d4c0cb8e970ba6287c30588a9147e2b0c6a685308ba72d8402c84211a12065c74b88fd0ba61a642e745d39c1e041c54682fd01760a4c2e98b630e3a06346ab45d395b617dc6ed85c11c36372c67845bf841617dc6ed85c11c36372c678459988420bf40ea8adb0bee376c2e08e1b1b9633c22a4cb63064e10840cb8e9716aa069c27584d30a0e2d8451f8a411a9a36da298c90f11d10cfe05d833d85261ad219dc1971d2e243c27a80ba831b0cb4099c32b19c902ee7078a8d05fa35f42cc85f71bb6170470d8dcb19e101665b18059026602ec05c81971d2e163c2c585bf10ba099c2988bcd06760cf419f818d01e203bc2d6832f08421a7434d86e716c2122c65345318b7e14c409984210176065c74b85d308421c742a4871d16c222a447e89828ba7174c34e869b0dce2d845af850909c2305a2e9c1971d2e02ec4e38a8d05fa35f42cc85f70b7e379c42e8af9145e378c18886270c2a3dd44b5818d194116fe29881971d2e02ec09989c7151a0bf470785d30b82386c31f8a8d05fa2be405c8dcb1bb233c46d685991afa0a4c576822704521abc2f784210e9e16fc3478db68bdf177c67a89ff0bde179434185d88c7f1d4c6e58dd88bdf27fc481868713c5179621085bf8dce1cf2298c1971d2e02ec4e38a8d1b2217842988d910bc202ec0cb8e971bce342c0838a8d15b617dc0c685bf0fc641f46f38d0b020e2a3456d85e48a63383c2e985c11c362b6c6ed8dcb19e106364ff86890bb1016609980bb032e3a5c02c818d1afa14c40cb8e97017604cc02c818d1afa16c417e8de71a16041c2cc8ddb0bee108447e8af916c606d456084cd0c4e142484a8b6112d622a451f8ca113fe267434245318a62271c2cc418d8842338431f885d16c63ebc5528095065628bc79c4059817601645b18d910bc204cc21080bb01720a4c0d3818d0e9a21746f38d0b020e2a3456d85f71bb62b0431390950b7e1a247638a2d16b2089c1148734831b069c1498d910bc202e470782870ba6170470d87531b96376202ccd910bc22be46a78d7d0b622b6c2fb85311bce342c083818d0fc6375c31386151eea01646f186e50ead14c659d8e0f0bee376c2e08e1b1b9633c2189ce1b0b8104ce05d8dcb0266065c74b8b6316ea2d7c2f78de71a16041c54682fd1bb22ddc2988313151a2b6c31f8aa510862d6411382290d5e2bcc7d7431399e241f45b181a70526011442e84e11b9602e46ea834f1ba62c3c388822704522d7435783ed05e600b41ab8a2f1bc637ac7009041142a23f456489e7062517be5ba8e0f167637645bb85c11c361d4c67882b113a635f42d8859915b61b540da85ef044e08a45798ec48d4f2bcc76245319b962dd46f38d0b020e2a3417e8dd916ee21743a6858515f235f42cc8dd519e2189c30a85e512d6063465085f51d8e1a244ff8de318be37ac3c08e010ede20d44888aaf0d1227b450e8a1310b638944e04133832e3a5c05d8b630b22) (ReplayFast.packedGroup 6 0x3aac7598b5b1106378c4448b531e462d440048b5f16c221347bc8f671d2e391c2708b4b16ba3b8c56487571dda2b147838b9f1e363a4475e8bbf1c263e047c88b571b9621745848afd04062fec4ee8e3b1886400c24a861d08b63a0c7b58d131526160414288ab1f32286a101cdcb1dc63aac7918f6716be0e947cc8a710b020a144558a1b1a263dac741845b1ff211046408e8c830f21cc5ab404f944e0a8a015cf23037a07243e78e0d03562d540db8d7d0b622b6c3748e771b1a386c3c98d910cb6342c57c86f319ea2d4c5a88d4f006e1cfc2ee8ea10e7a27947e18027006615645af804f037a2d6c0e487cf109600ac68281ab03922d543e3820b0e1a2d5a027ce971c8e2a4459c87570d523e6424f402f91c620ea015c1bd1c1a06ac5aa81b71afa16c456d86e916b61f3c73b8d8d1c361e4c6c881c90cb6342c57c86f319ea2d4c5a88d4f006e1cfc5ac85dd1d421cf44f28ad71f8600bc01580270066061c2108a3f08ba2d847bc8b5f1ece3e6442682db120a21f444582030af2013c1b28bf71e4223ac5ae404f856a3bd45a98611009e1df44bd420395662d844268fc31d563acc7648757142a20ec23b8ee51dda3c8c10142db9d2e391c5488b3916ba3b8c3ab8eed1e0e2e9477c8ac50c25061e16d81bd1c1a06ac5aa81b71afa16c456d86e916b61f3c73b8d8d1c361e4c6c881c90cb6342c57c86f319ea2d4c5a88d4f006e1cfc2ee8ea10e7a2794425869b1f8600bc0198559030e3aac759865d15663e64764874f0d520ccc5af8b61109a3d9c45b8ee51dda3c8c101465d837a2d6c0198ae3004e197457e8b568c273c0478d8f170c251df62b88e6888ef254c4a884770f1e1df45778ae691d713841abc2f306ad061e5ad8ae31cd60b6c32d86f316a2212c34d8ad7056a39dc5ac8ef50d52236419982f7030e2d8448085b316b9061e5af8b610a0e061c2708389154519765af8b5d1c8e37fc5a88bfb0d121762309c65d0c3e184a2bccb610a0e15e23e7c1bd03562d545ad885d16ad1c2621084130f9d1aa65ad84d10d36212a33acb5b0d2a2ab20d1c6a916b1003e5b18013001e068c33a46fd978a2d72120c2b51106090205bc12d19b9013e5a980b7009d1ade4848bfb13c5197e3a98dcd19e1180674f87088bbb2d445a98d4f19ea342c7068b5515f235f45ab85e31c42378a26cc41b09b114965a88e6f0c6e1ada25ec4bd16a913b63a69004897b217484d445189da407a225c2331b2511064b98ad91f4a3aac7fc8b2f0c39092e4ff824a85ab3e9439585e284d73a8454840db81b62d6c09682d905b6396a06dc2d91586036c5a9860b0cdd036e58c826b16b20ac411584410ad60b545618a3f11b6130c8508a8908a209ac2208b590ad60ac411582d50986000451c80c70896428450a88db158620ec51f8a89097a245c16c80da88a32d743008b5e81b741fc561894110760c6c1ca86fd08a2334c306857d0e4a17744db88eb14a62a2432f852501b509ae16a82f70882109c5618a3f11b62c6c3978a8904d639ac575426b96be09ac5d5460185ee09ac30042d585aa0b6416d812a938709dc6c9444191b628fc4828ac31632166450a84408feb2c6c3fa47698e4a1da21ccc5570731116e4e1845a93d32fec4f447438d6a2b6473f8ede85132d6c3a18bb30511279e5ae808d079107260d481c916a9279661089c70ea9275e2fe8adb1afd1f8e6c887e284073de410149d387522b623b9c4bb0ee6271e7db8eb2931b3b8c4c68ee4918f2d4c04d805b0d1602d446349c18d2a2e6a4ddc4e104ae08645fd903a936b14bc579808e8e0f0e0c383499d8a16305a311cb510aaa32ac2f88d310df2188a25bc4130a0e0c9c25b4991a02e35543194797901a1e5c40545b981ee2d7c2ab8fa6830f2d842098579146a14f40bb81870b7106ce16b82d903650d4e177835292fb2d8453f84531da917f62fe8dad1b5e2edc4b9449f9dc62d747768f07174a127a4bac9d7033925be6e58b571e9a1c145678de315b125b650a839492d704b458440af8be602ba4b0cb531a1235dc6e749359b5a350c083492b95b2350c35a42e196c2141c21f410385c2040c21e49158c9a3bc2488c10715ea342a481cb591852413241bcb630a120ab23dbc699170d07565b181d5106d10be540842f189d18864dd87b70c4123de3748d8c8eb72d6c3ad8aac917725cc56c48919122324a458ca15136921fe50a89e090f328545c8486396c613ac83c485b92120c9c50a831a90872d6c096849090833e8478a8dec906b3a5c25d87731b063acc2c38f851d3e405c72f480f940e2d7203fc07f207d041e0838dad1b5e2edc3ed47e391de36646d78adb1afe1f6a3efcb551afa2be455547bd8c66405c57c8d7e83ff2dd40ff43138dca1ba45bb875306251e4e37286e916ee363418941ad91de06b23b9cecf1b851d5e7678dc48eab3b3c5cc474f9d9a371239fc8bb153d1cf645d8eb88e1721e454f470990f23ae230ace030c291c16701900a8bc317846ec46f18bc2376a005c5e100150bf617e8dd88dd30bf46ed46e585fa002a36ac7df151d1ad63ef8aa88c671f7c6eb45fd8bfa18ca347c5fd1519041e08386328d0b13b428584d6886f222c21b45b3864e2ca20cdc19b0b65020639f8080873b1dcc5aa4173837205ca0cbc19716c50bb621082ec834b069458f400d801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38845ac4b9981521cda5c8cef9169d19765cf90750c3e2e62156cb5316ba2d8c42e8bb90f8e0ab45c888470cb90ab65b18bb9025a2d845af80090a120ab25dcc8fd0b9d0ab6156862e836f18cc0db4bb79a8614aa3b2c0410eca343a4d9cb5d01220d141e4491996c214240bf8e53057a05d4028883b0402246448d82128cbb2d7c2ab85b91f4e2a9482d820a835b041c6a181ac87cb2d744d98cd3079a19745db8b5d01220f941e84bb78c1a252436e857d0a7a0f7c63d48cb944a34044654b799f562de25daccbd17312eae64e8a5096e3294430c460f9ed62dc20d4c1b50352183a5d2ceab17262cb43854ba191b234523ecc7d91db52d3e5b28f011d222d3c5cccbbf1d7a2cec7d5828516f33e445bc4b919c422d625bdce911d7a2efc7d58b3b1f2218645bcca7114a118a678b8628969b2d347c7487590ea2f025bbc8751f052dd67098bc096e3384c7c14b679e0e3c725b2cf0517412d3e7828f1c96972dd45bc46e58dca2dda59dcfc317a92cde7e18b6694a33f0c5b249b799ba29420a9cef502a502ae0558b588c4326dc310419b83362d52041c08316b12536482894c83b3067c0ec490192022d723f0c7e116ad0b2e1658b588f9f1f3c5ab435186a22d6235bc6b716c51c2620d87088feb1a0c63f40af815e2d52337c7f516c10036061800c85b30b6433743f18b160fc2396cbdd16c512de25b8b628dab18cc36a42bb85762d8209fc2e3027d0b5e16b872c85b70b6c54a46338bfa18ca58fcb1f08f9054e6598099144e054a48bcd0b1afa041c5aa8cf51942245a516ca2d006d19765a9811b00a20f3228acb610a2a1972597c051196628d20d6c1ad1b5902ce0538c6501652ca64608b9e86af13dc1ab434d94f23b220dcc1b909722e541a6416b82d6044a590ca251291020e04d80830ce52c7e2b88f4f087d0dfe0cf82bd06fd2c5658e8ee093bb27745ac494d942a23644a6413b8276123409c4b0f8d2a1a5c77a4b078cca35941f0c09107c12bd65ac817f1d392bbe023834c95db19544d4471d92121c7254fceab1b96038a221c69518e6110a24fc7cb093d10962128b5e88833aac6858b53153e1102569cb5113f22b4a4a3c2f31419156637c85588a03250c615894680ab015429344df89b6140426a4199844e06621f8c4df0aba0fc414a413b8272124c09d400b80162ddc6e585e095c73a5c6864acd99ea41624e9c9d31f492aee65086891ea52abe35787ee955b3d346e78aaba0962aa637c8252953f3fe419d8f851b0528b63e58d031459271e3a789c70ead1be669086f91a3d2a661c4905c85532d7c27b82a904a12a56755907314712a4e50d8b5e95233a847598b4a951f2cb47eb4a8d9d2e3fe243dc85710f52a1653c8ff8867737e419d8df68047008c0108f5094f30b7416f8e8c94c70bd417c8e8c8037006400d8f5094a32d845738c370ae2394a51cc4bb165a1dca516cf27042d18be47586248c571924317862a8597206416540ed81da2d4242dc8e110b528762c38dbc929f33d44b98b5115b2253a50dc04507da0bcc3f78bcb1f711e5e5ac864f10321e5a2a6c5630a99284e6f983cc90ff2c9c32a8ab4905f1a6c43f47e1905e1c4c3f04a0f96323c0a503d06512dd27b659c8eec926b366449a49e396b22c9c63049dd902a18b23b7caaf0edd11362ad844c8367378c0d949b58836242a1e7c3cf09b125ae5978ec892a71f9456785428fcb405c3f244559dc23b944608fc31dc2115477284ba92a33b243ab424b8d12092a425c69704fa212a497c55b166519765e48016809b24bc32e404b809a012a49dce9f01c5245e41a86331bd51f966f18deb0fca1852480c2f30aae3d0a475cb5d07da023430842dba0e60b6a43ecf0d07c63c3a41acf4d0e5625ba3e7cde30f9e2d62071ce9701c51dce74f887c87a7378c5ac8e971ede20d43b987cb12de3a7a071c0e305561f2c56c40e39d2e3acc1558ec901c62b620e2cb5d05e60f4c12b806b1e8607120d9d017036522ae80b9064862f0f7c10b4315862e0c5243ec73d0ee51f3e6e58c8d0f9d20e66f18deb16b2150c30a872b0fcb372c56c47cf92de1cac7a6477d96c6109c54a46fb865630a2379cb63083634a235bc5091e591aa65af82f30fca26d232ec93b1d823aac37d4425884a00c232dc38d1bf50c5618a86b28c2722ac7cc8a1a87a72d74179855707a518465ae82f30aae0f2a2c0ce0f04fa38322accd0b020e372c6ea8deb16ae2d4c2fc906f2096094a20acb61090e10540bb856b05f50d461158f2481332d4c04c8119118905761a886b702b9127e35a8fa51d2e3fe4071861c83572d6415e8ffe805736443f18dcf1321009e0de802b004e2d5c5ad81ab16aa217422d44779ff23e147f88f5088b725ac5ad4365916e38ba199cd8d19e238846e642db95a212ea101caf9202e06de57c8e0d16ae38846f181b39bd625ba0c3c0f7031500ce2318242804f06f45ad81ab16aa07240138689160e06cc7d48c04804f06ac6be85b116aa06dc56d86e915f2364467a8973202e3ecc0058b77037a383470d862716a200ac01380330392061c3818b56830f2d4c6858d4f16c233d45ad800916be2d5457c8e0d1afa00dc39f818711121774750873d13ca17446be8b5516b622242ee8b5f142a080c7908afb0f8e2d7441c8557041603dc7d3420395f233d470680371d42) (ReplayFast.packedGroup 6 0x2344848b3f155e205c39d8bf3194902565a98a150a1201445aa819f16be138c0348b5d07da02543448aa6812b206c5af84e30a12167c0148e6b049234444db40698d322a9a010c01f0042219a031cb6100a22d545af8b63033e138c2e0405180d20144718806280d32d845af806908262d8a034c05116c6016c79b8b5e80b72d84284885d0352286434a8aa680a3014402d806396ba2d7c66382f307da28545b180d90e1213840348b331e2a0cbc0358e6301220f24699855e80b701445ae83ed16be0bcc5b08b5300b60adc5b181b500c61d940bf85090e12138404a8e6b0492345c54b827b09a9025602d805116c22d8c2848b5f0e12138450a8b5d05e621741f68b53056e06d4031876502de00945998f15090a1a2c55384d50d12099c2db406396a62d7c5b08b5d05e62d8c38484e116b2092459984851e2a1a2c02d81b50a1200941f68a15154e1354344826717b202a453a405b96c22d7c5ae805105e60fb442e8b630e12142404a83b900b60c9c1818b0900d62c3c2d9824702e9016e5b0809502fe21741dc8b630a122d7c270870916a62d7450a80fb1d562d8c0288b53154a2d7c7068b5d00b23a5c68588ef1a9e3b947b3819f0362227c6be805b19ea041c55d86330dd23ecc70d870b118202bc1248dcb0f9e378c49587731d3e0aac7768062815f21745b181c9109619dc0d8819f012a0ee45b0850916be0144270870916ba0bcc1f68b53089e2ccc78a80af16be2d7402882f316c61c24270844f01ee3a5c7558e0d1a1623bc0cf8d7d020e1ba45a98d4f113e33d43198fb31c363dbc02c870b10ba072455281b100b605cc33b809516c20fb458e880110f6221c76d8af715e21b8c08784cb0372391c03580dd02de148c0b583c8821f2d7c179870909c23c545998f9917623c8c3578ef908aa023472a8e64815f02bc35782571cc6135c65982bf03ba05141fd40fb954e13542e084d30d320cac08c8e6b0aba345c4db8681090e1a2c07d830d0b2e164c15f810e8233242442e83b916be13843848b5d05e62d4c59988731c421e743cf80af058e40a4357410f965e043a057cb5d07da02344f38e5507963f0404140959c422d62031cf9916c221347bc8ef91e462d3a02dcb5d0012199c317405190ba2d745af8b6300a2018c057805b004a02545a9856104ee237c140869d1719025604a8591175a290451f8d05142a2bea04ac1b50a221c245a9874d18ee025420c405b90ba0ee45a9805b02a201a45c684c311a102be031872116b1025661d817901ee1c3c40e40698d36084a031cb5300a22d8c2888b5f0e1221745ae8b6100d20ee40bf874d109602540da83f10b52207408c82a30422018c51383f7013a325c58f409596c62d7c38480510a2201a45ae8ba916be21745a987090a22016c5b0874d0772212c77a830302fe42340a88ad716121a6c0578e61118e025424384b90f02061c3bc41199dea0c0c5b08b5300b6145451a853d0ae2159421f820f11c6284a057c0010a761c343c0818a812b21745a98b610a221d344258b5f0e120c0c1dc88df118e026c1fc83f71cd2121c5c58565087e04741b68f5880d32d845a9805100b62d8c288885d16be2d6458e8069036a009415b8797055a046470888f5185e289c04e8847012a2114432880d0fda080439880af0fb2002422842ad80a22d645b18b5f16ba09242d98b6080d338845ac4051942a23f402880d9068901465b18437036a217415683b9142a2d4c47e859b04962d741f68b5f16c2014400c801f004215ec048811917b20264014853104ce18342e7804708a2211c3b688a30e1a1b744c188d91291014602882ad16c205fc5b1850916be2d7421b83f1036a21741dc8a1516a623f42cd824b07da1c244f0884707a2163c133806916c214245af8a35087e1a0447185710aca334c61e857d09b637cc07880f3008e0eb459543d196c610dc5af870916c214240da84cc868b20bc4f08213825a0a02028c2ad16c205fc5b18b5f16ba10dc1f8885d077228545a988fd0b36092c1f6870900a2024408c8bd907a2098c14883d9068a15bc68b8c971231014647e8a1516be2d8c3848b5d07da092c5a9859b055a21741dc843713c22d840bf8509036a01442c7826700d22d842848b5316ba2d7c51a843f0d02238c2b8856519a630f41f2811f023a32bc2be405196c610dc47e8a1516be1c245ae83ed16a6166c156885d0772278404a88470f8e2d840bf850907e206d422884df00a208043da82130316246c2a544df96c2142447e8b5316ba28d421f868111c615c42b2856f187a137c6f983e480d333ac028806901e115f67ab857d0221152e386883b11b2260a21bc8fd142a054421b89b313560a0221bc5850a962c4421b454b96c60ab45af885d0e120ee4570854b15ce2bc45cc49b3825a39f248cc4e108ad152e5b0817f0a1228545a988fd16ba0fb429c827702d215042a587151cc21f1c471891905e626ca48cc74d12312b862c28ae1162210da570cae115ce2bc45cc443791fa285442e874d086e2b5a5ccc85d142a23f42c2874d086e2b5a570c2ad16a6285447e8b5d16be2d8c38480090aae09dc4f0812d16c2346c1168624855b2d4c1258a1511fa166c5ae83ed16be2d8c3848b59163a09241568ae1177206d4794882f0dce2d845dd8267070a13841798b9897772d8428484cc9773)) (q (ReplayFast.packedGroup 6 0x1a1c4d045318ade14ea27dc4fb1ee614c22bec6870af9164e32686da8673271c5b28b7b0672256c65e457d8d061b9a2b7c8dd0cdd15964918e2e8217130c085455d90b21dbc5b7453f8f86403a298cb6111ae3e5c47c45159f4a09aa093c12716d910de6c8843687bf36446798b551afe25cc1ef4447888e1552021c04306ad13de679896116a1137e011906289b72d4c40886511539132e236906e87bf2b646aa83de8973008c531900c88ab1a244b844519d56386c7b78a3909763d3419d8d828887288c346443796aa35f457c88ba88331a2458643fb95223bb21f4cac30e5e1e421f2c7251e810f8e82584b487bf33cc5a88ad919ae1ad43a182f514dd0f767b68b7687b7412c37c847886930d2435943d79e1a3c3c1ed83e3157d0f567558a8f0c390f467e48b5280d301a423c43459ece2d7c5b08f79109a0d121e7cb61158619ba1e5cd83202109b6742826d1d0240545a343b996ca3b9419c8b7b1dda32f4764801b08f10ede3978ac30c16223c3c843ad963a2b0c470872f0dce2a221bfc6030f450db632a8324868b3b9410743399df22d947808b6716f50c3634789d686172c74573430990320edc2dd4303963a2b9a15fcb1d1e050af63788d8c855b25cc4d287da85432bf458d8aea853f23041074119a0e6046214ac3891f3909fe528828483f32e7c7648e91177e3bb459d907503f1085e5e88e8f192e24ba0a5cef90b0e1f2c6c182370295083e7558ef9041d084e24a89d283cb3c347878e8107be272410b81e4842332f42c6858707f9052e25d814a841f3a7c54a8eb316ca2d3c7488eed177e3b2459d801b14f20a1423c8baa822f045c3bc4207963a2bb2100cd4d1735052e5ce814a83f30a1475e8b7880ef0cec03b41e5892a29a20ecc6ab1be907567468ff88373154c14a416b964e05aa0dbc3a90a5506a636a8f4c830f2edc2fe40fb81f6061c00e8b6303523b720d8c307069d061e00e8b5b030e16445b14187803a2d6c0c38b6083532d6c1158f3283472244651419f91b235320cdcd4d0bcd061e5b18179836a1df20bac5bd0b7505ce746901082df26e444e416b91c228541f4414f902e3ff2087c74f021e271a08ccc2113ca043e5598d4081f700745a98b6316b602e42c88cb1036a0adc365823314062d7a071c66704f1034e74b893a81a30f5c1ee8b6c81672d7417983ed160d01e67868f0f07b60f8c6674069950a2d1a02dc81712fd007600e80690d2a2d8c5af8079003a01a45048a190d2a2d8c02d89e10b2214d47d4405b96be2d8c20d844500b62d54271819f00d200741e7907f10a62d8203cc7110842281433b8b6109c21b6428484d280b701a450c869516c6007402d89e10b222414221405b96be2d8c20d8445003a01a4069907f16be2d8c270841b00b601a600e8069140a00745b18079114201a203ccb6316be106c0348a15088a04b44f0406996a62d8c00e8b5f16c2142420984e102320af40bf814f15fa2c0c0348d170d0202cc00e8b6316a62d847908b5f0826075408c814f01a22c0c28484e100d22bf468b817f136e3b843a08681090e1a2c03c8ef91a1623bc6a78cf5035a23dc6f182bd1d562a9402c8e971e4621347bc8f99158a3d9c071801d16c62d4c5b08f2116be104c0ea8119029e03445818ef91a1623bc6a78cf5035a23dc6f18eab00b23a5c791884d1ef23e645628f67036a067c7068d7d1c36245c6508ba51ede3a7c4f28b9d1d222efc59d828514a229c47c88fab1d7a043c65e40e389a62424195874513f6372c0718ce504ce02a454b40e39c1a386c5d28f6f01c635f41bf804501f5038e67a8d0b19423a5c70681b701c502ce5aa837f008a1c7451a874513f602ca071ce9f13ca038c5ce89c702973a445da407982fe0af45af84e1082614240ec84cd088a135c0da81b10e8a0cac35789fb0612026c0d1830b047a01e40b282a10b6e03d40b1814b0672113c13f829e81a3053c08c8b6116a62d8c5af8af502de217400e8b63142a2d845af84131e4213845a9814f0232142438a88e3154a01a40688b5f16c22d4c57a816b16c6104c284871511c6282c24382bd09c200740ea8173099639840fc879d0f3e0ba404c850114a62a8a068c6b712120cac06889ea82df2d5452a86af067d05ae41b8624829f04645af8b63003a13845b084130a1228545a98b1514161c544718b0300d205140a7801d16be2c545b184e110ba05cc42985911ced053e5aa8a55067e0dfc38e86af146a27ac4fd853e828b200440189a882332d8c5af8b61003a13845ac8b150232007442e8b59162a2d8c0a285911ced051600e885d16b22c545b18b610efa06d473b411996aa067c2e04069942a2d8c34c867700d1043e74b8e9f1d563dbc54f89c681f702cc51a40d195ea30a4481852f0f8a053c4bb897901a102be5888ee0812b155c1ea406396be13dc4ba405196be155c731401d96be2d740288b5500c6007450a80d90689018e48488fd0fdd00765af8b61003a104c5b1401d803a286434a8b6100a22d545af8b630a12067c2718aa6803b2d845af801d08262d8a00ec05116a62d5400e8a9900a22d545af8b6116c6067c27185c1012900760288b5316be2d845aa8b5d142a0fb40318b630a12067c271881b00d202540018019003a0dfc01f82070236066c5ac8e2b03ca38a45358b1d02aa36143cb84d30b5a) (q (ReplayFast.packedGroup 6 0x92c60289050c5e2d4c5af8f67115a3a5c5b181590d120cbc2708c170a1236440058cf3061a0af45bf85d505e601ac6ff884d1a162c0c77282711e463e646f18b591ef2277c6e5803303be07446bf8da30ab20b4c01542ab96aa1d3420c888b0556427c588885901ba1de4243803285572bc47f6857e80672d642bf85e90ef2345c019853c8497001c5a8885f14d62d8425b8b5e824f2d44003885f0d12399c42a87591cb504665a89061000e2d8c5a88689065e05647cc82ab1ef22d846798c8b172e36441868b551afa3b1c00582bd12e6379c57c90171072342c3138b5f1ece21342e884e100ce3aac5d2824b142a3a5c70a8eb115a6156477282db02323c8c09342ab96a2001c42f8b6116a622245b18b5f0826138414f8c510b950a7e48489c0847b1bdc2f14211902e341a107ceab0bc611dc1ea41f9893e0f52087cb5d0c7a11c454d86c2800f383c5ad8b6119e61a3c5a880071e4636ec4fc8d0b03f23aac3b78c050bb23a5c5b18f9912122414834820f16b2378c5af8b57109a13842098afd0e22305c2038ae70a1236fc58b8b111b220c345aa8d7f057a25cc3c98e1b0c4a2e947b78deb1b96144c53683df0d6e21bc43b81191d3e0aac371810f1ff23bbc1a2420f82962d5a0fccb6116b612dc5af414b95fa0c0a032c7d1132900ae5d2829e800f383c5ad8f7916c233cc3478b511dca3c8c5af884d16c63e6425b84e108261dbc6028e971212305c2848d91061a1ba437288071ece001c47b8e1b0e1623040328ee51c1e2d445ad8b5f16c212dc3b78e9719e61a3c5b1841309c230144848c170a120c3437486e5100e001c47b8e1b0e1623046f18f67041e2d5c7558f9916ba0bcc426802b1e463de44ef8dcb1baa37ac22885a90e4e3a447768bbf16760a145288a711f223eac75e814b05e613844ef8b51180a24243b7867d0baa01ac1fe8ef91979052e68582111d3e3acc11e82aa80cb2d546be89730295001e7b38e0f16a22d6c5af8b61096e1dbc74b8cf30d1e2d8c20984e1180a242460b8509061a1ba4372880716ae36442858eab1f322d74179884d1e463b947bc8b1d1e7a399c61e87c316663c542058489090a01947da8d0b1b9e07e45b18b6116b62d7c20984e116a212dc6028909182e14246c88cf30ede2d741798b57163a30f478a8b33090a01942858e670f863cf42058fb51a16373c2418ae715e22bdc30b8f671c1e3a5c347830d0dd21b9440385051d563e647918ee50b42372c2c58cf11baa386c38588c103522a5474f87271d66001a0fcc7bd16aa35f47d98af912c600dc70d8d83046e07e2107ce0f16a22d6c5af8b61096e1dbc74b8cf30d1e2d8c20984e1180a242460b8509061a1ba437288071b223e644268f231dca3de45a98d09029a13dc6bb88f713223d9c70d879f0e16046410743138452355a015cb5d16be0bcc5b0884d16b22c747918ee51c1e2d6c7bc8cf30d1e2d443b78c051d2e2d8c7cc84b712123cdc2098c17187a14247b38b571e2a2ccc1868e67090a1ba4189865f0f86019470d8b45174a342c460802b0f72083a3e1cfa9180918162ca860482973aac7b7820f029606ca29fc8ed12c61552165caa91f4908f64b5846c835b17ac6374177835a0c3208bc2cb0a7e1552061cb5b17ca045c19680c30349045e5ad8be5065a2e1a062cb5902ee335408b823c80ab031402a47a3986e2a023cfcde31bd62d640d98f4d16ae163467b82528b0f161c81a47979d1a2a3208cceab02311e065b18509036a104c26645f596a22f944fc82088bcf2d4443885f513fe179a3a8c0d90ea11df65b184e3034e135428588788edf27fc3e3476d9f0a3d32239c4730a011ade68583df1b2235fc5aa8cf316a21adc37c86508e9f15f4008473b91c2419a0fccb931d3e3dbc46081f88e4f2d847bc884d17211ade6bf8d0b19e636441ef83e315951ace64a85548423378c35b8deb1e9a19146f186b71bd636446e586b2824f16a45bd8ef90422049a38ecac519791c5623c8cbc8e1f1c3c5028b608e1f141c4c946b58b2a1b9c50745f98bf233dc04042d399e617f46ea8deb16a2150c30a8aab0d69049e77c8b6519e62d440938b7b05a602022accd0b1bc633cc4b98dcb15b22d645a885590bed1bde0118a63075114c637385308d6f33cc18686b6859f0b3c14046dd8c7a272a1f1cd0b16a616341f146db89761dcc0118a63201a06ca25cc68f0bfa1ba43198fb31c361dcc25d84b9006d1ade6e58dd48d6733cc5a88aad140d19763198dea83f33acc0fc41279ede3b9474f8773024d0d167bc8f67068a2b1432e467f96b619fc33e8db08d5719f46938b8e83f312ec0fc467b9d0a01742e041279d66049a33bc8170e4e2552337c88318f919467d286450bc506a65038af90c8a35fc0d4462f90be19ec2ca8fb0864b2d64327881906491816302853a8c4b33cc1868b510056405c6908d1f1cfe1bdc76f45518b7a3af22a6c5510a99174e5ad88830ba5179e5a886310f9117065a488f28b7b41b45b345a99df22d92034d07700d23f92063cb5b018e1efa2cbc87f0fe5128e5128ba0893b39fc36a43b996b214ec394862c869b2d8c2098d4a86732c74325412786720d341dc41259f123e2c24e812309460494093456f96c600242f743db85fa1b921c4c4e1064e0bbc1c1835480870e2402142d387b632f2167c2d3059e) (ReplayFast.packedGroup 6 0x1b947bb884d16bd002e74b800a85ab378c5ac82d5041e1b723abc6f705091d565b1800708262e0c26a46199d7a1862165cd0b1b962d5c67982cb16a11d4674286610e090e5e6e58de3191a3aac5ac8b5714da34341cb4705a07a2f1c289870505091cf675e8bbf1f56144c39382848cbf386c32f4397a0222f441cb8a631cae137a39acce50475186637b86188e4f16a452844df87f6404426f8fa48dcb21d4372471d9dc60fec7808b671d7a2c040f68715a07a2f1c28986190e0b29443128f6719f91bde35f8a5083db3b8c1fd8f0103d91b9628985a916e110ce7b38b4c859b2d8c21a843316b6164402a82cc8cdb1cbc336440d800e22a45b18b5f09c2106c5a880db014241a42f3840d0cf102865a880fd01411b8e31b8b3e8dc32d5c5ae863d187d1afe7d585a88cbf2a543b68450877f2d44438865f077e3ac2050cb63000e036c05046bda04e2a7454544db91062b0c26d43df9bc6372c68583df19e60c346468d7f16aa36445ab906f0c8a156235bc1870de118ce31986f08d1b22ac4b744af997a16f456286b686230c442de8f01095d07b677181ec848b285c34641f594522a22080c8e502020912087c1f5021e1e9a311c2df03ea188a35dcdcb07b51a160fa8fd086931cac7d24315862a250c19083488653108c19486671d7519fe50a896880cf1a1c033466d9032324c46a897c8c0b3aac203840b165a34322faceab20261b8a27dcae312a104960e38125137a21245c543e3914a13ec2aa42cb896a0f8c16545c9800e2c6435d89388b273b9438e8ebc847b378c4a8823d0dc5002e107872b00150c5e20c84dd0ee63c347878e81062e06ca03acb19057601d22c3cb530dc2164a23dc26b13d90f4e5a8867d0d7d09b656283d283db09b417281ec87f73aac1fd435388f641041a9904484db3b8c5ae8e850f7607b6755826c828f29945f785c88057083c2c38ff8800f2d5c5a8800716c6051c0158b530b2207b20a6c3271501051e5ab814720c22d420a3cb57028e00ac5a9814d16c62d840038427028e00ac5a9829f172d05366f38b54828f2d5c5b1814716c2001c213814d16b22d6c115856b00562d4c5a88b5f1456155c17984b702d20e8c6c98ec50c1613344858567011e142c4848b55058e18122ebc4f719fa0a147c6861288e3008c53187e6828f2d5c2fa8b5500562d4c37285f516aa00ac5a98b5116ba001c57e863d13f219b433e88710d7a29343898b63041200245b084270cfe2d7c27081af08e21a1430581470bad1b965ad874d0e0517d65ab8b6316c2001c0048b5100562d4c5ae85f520c105de34781770dd236346f1861b0cba1f9432285428d772d4443886ba8dc7254459683448dbb0c44596831e8d6f3b94808467f96a200ac5a9800713f208240048b61084e142463646779926155439188128cbf1b745a844779df211da2fbc68f02ee1ba4372838916fe386c38584dd08323c347878e810ee6273c516414d805605345a8459d8bee12d4750859c830f1a3c0c3830c8c671f8c47789348c4b3e4c81c45cb9f222cda2d4cf91207115fe7b68f7c8abb3dac5b545319d421cf2289cf99167513de7cc8b40893f30845b244778eaa2d9220cc8c116c9102e6108b9c880f1d545ce43d38eaa2e7a1c4c6331f650d1e80b8fb2868b2ce43ab431f96723bba188cec91ddd0c262d6808d03e22d72155cb4307a907e663b877c835307e40d4427b8aba2d52010c53116c1006600c802084f31d445b0406598360192138c3891f45092e344867e84672c9c33b423186122d5a0a7c14f16ad0816495846c83ff0c445a98d0b1a9e18ca0fdc2272059005643d8b5a801b005400641f982ee1ef20efc6271749074670d81ff174900ae003802b16c62d8421381df16b215ac0e88b5116be2d5c5c0906114560e8c0b48d931eba0cbc48541df83a22d840ef85d116bd077e0e8802b000e2d845a88b63084e2d5c83081df01fa2c7450a8e6716be13847d0848912c607e41d181691b2613344858ec50a1624242b387cd072907e6015800716c22d8c2138b5f09c23e841798b5116ae41840e881f9046608c43578a030942009c230827883f32d5c5af8b610056001c5b1842709c23e845a8906103a2302422f8c17121230120efcb6116a22d5c8308b5503a2168460241d1800e00245b141ad989e2a02093ca151f52278208cc7151d79019e0d68b50806716442e9402b80562d745b08b510232049c5ab863d16be1744457803310e236fc10889f9142a399c07e8a870a763ea46b74033800e2d6c5b08b63084e2d445aa81a7006613340338070824f2d745818b5082332d8c5ae800716a216445818b5a821f0c7c1a340d396b62d8c2c889ad0e6900ae0158b56818721c44fc810e80572d747918ac51df22d445ae89f900562d6c0038b630b223e646e58e0f1bc62d647718f7916c233cc3478b5f1ece21342e887811d56364418682bd1baa1e4c70d8deb174a23045ce8e9100662d546be843712e61c140fd8de31baa37ac1e980d3040900ce5ad8b630b22109c061832b214500ae5a88b0316b9001e0038b5680173aac0fc4007800e2d440058b5d0c7a2bf477086891d26267c4cb400b82322d44003885f16c2049c5b1868914d60564197827b04e217642ea88ad13e628045af82f309c237fc0358c1705562d445b0800710be04640938a6b04f6)))) (q (q (ReplayFast.packedGroup 6 0x41cc0c1857d0dce019c44286311d2e13bc6538d0d11ce114c23b8e8d030b3a44808855104fd060e0038049064504060698b5716a21654080417981a62d5c5a88b530b2a040600382bb1f5241fa069cb5900aa2d7c1798b6309c22d5c0038b51082619fc0698b530562130c0808b5510e2060c37385610c62329c23284cd02f21db20c1c0490646001a0bcc32b1b2504065b1841316b2138400381a71a561354196832b0e69034e50a80070cfe2d8c27088e116a2257c2ca907f1a5606bc3738fa9114e2d52050ceab07f6404c2de84770495012e5ac82b109862a0a024c05516ae2d8c0038b5116be138420d8b190092012c193899d1e1632b40d78e6716a22d5c5b18b550b7221c453380070e5e0b5c01085eb0eea028446b8c930dc632aa050cb63000e29f453f8add1f2a42b2025c04916a22d5c7338b5f00aa012c0508b548097001c56188e116c6106c2ab8b1905e613840d38d2b09aa24240258b630836138400384651f41012e499896c80932d8c5af841b000e01542ab8b1905e6138402481b509b224942228179000e2384499896c809301545ab8b6316b2034c5aa85b916a221c41158b5f0836001c2ab8b1905e6138400681c505620824193899d035e299c65689d909ae06f40dd84ff0cce1534454821d1f4e2ccc0b1816d02ce06142558183020219941668b5116aa21c40038637009227fc6b985e70bda1592024cb63064e2d445aa887105e6138400386790432084c5fd8049009619f434c90690a4a014c15242cd87c6363c56e84a90e02075c49e42a591ba0f32109cb63064e2d442bd86370cca26ea104cb6300aa2d5c0698b5516a221c45af841b000e155c58c82f309c22384561820912120cac050896d0ac218c44998d930eaa10e2104c05516be034c5ab8b6316aa106c2ab82f3001a242c0de81bb0cce10320e2c05516ae2d8c0698b550b722d444388b5f0836001c2ab8b1909c200345a98209064e26740d78a67028e19f450c85870aaa235c7ca834f121632b40de81bb0e72199c51f80ad043a38540e2420996a6034c5aa800716322d5c470834f0141034e5af8f6104120ac45b18055034e2d7c20d82f30aae001c7d3808f01ee1bcc069890901b619644c1420996be3d845a98b6316be106c003907f121234aa0e4c5a90bad05ae75588351a1a084a087cb930e16008c53183a90fc9019e50a800711c22d4418d83150c623ea2006cb5716c600342c88afd029d003602a8b57000e2d444fc81c904122d7c0878b5500ce36fc0068909142a248409589810abd00365ab820915fa001c58c800d08422b92006cb5116ae0724003820916be043c5aa8067001a1a0c140400d96ae08245b18b5f09c2135c0e4810f16aa019c1668b59054a05ac0de8b5110e2015417989f90c7a1ae463889bb1d620d7c1d583c1185a003424d42cd800e2c645a88f031cce1b9a152cb5716a207241048b5f021e2d54438863d13f228545b18007158623843428b19054a108420982ed14521ce2152c1c90412001c5b18b5716be28545a8810f16aa36fc033805505e613841528683025626042af42a5942a2d446df8b5710e22bf44fc863d0d720efc758844f13d203dc0e18fa8821f2bf40038b5113f22d8c0d3816b121228545818971021e1d3c5ac420996a22d8c10481a700aa2d5c5aa887116be106c2708b050b5d08265b18b5f083601542708b5116ae18f41528909065a0cac2d185af12e203dc34c877715fa1c020e4cb5716a61ad45a88b6313f22d4c104867d14322d5c00382cd063a06d40e48b5f01be051c2e4431d96a22d4c4fc8209054a2d7a166cb5116c627e45a9820916aa069c5af82a5936a2d8a125ce91069101565ae805516ae2bf40a7416b96c6001c3388a0e829f001c58c8ae6821f001c58c8b6321062e5c196832b0f6e2e8a02acb630b22043c0da805509b22d7a02ac24b16b2043c5b181b50b222d445ab8b5d0c7a001c470805510e22d7c270841b124a27e450a816b088a252c0a78a8680ab092c5b1810f036a16443be8b5d16a22d5402a89f9142a0b340388b5f054a0ba45d185a30d550b365b184eb036a16445a88f6309aa242422a82cc849708ac3be810f056e2d8c0da859116ba2d444fc8b8f142a2e8c1528b5e821f2d8c2c8824b16aa1ee4193810f0f722d5c125877d16ba0c7457e83d2821f2d645af84e101be106c0d78b5d16a22d5c438863d13f2001c397810f029e001c5938b5d0d8228f21e9cb5d16a227e45ab824b16aa18f461f431d85622d444fc8b5510e22d8c2c8863d05be0b7417185f10c460c741e98ad30d323d743658b8b1b2e06f404d8a670a5e1c3483547b996ae2d7457e8b5116ae2d7431e824b16aa21c44fc80071586238450a8685187d1e7e20d890a84972d8c2c881a7049617bc5af424b96ba2d444fc8b63034e16445ab863d000e23845618a150f3e28545ae8b5113f22d8c0d385910456092c5d186f316bd1e7e5ac872f02d62d7c3798909065a0cac42d8ba31296168c34c8b8f0eee0ad454382f91b351ad60038b5101b21ad23becb5316a236ec5ae476d8842305a13fcfab16ea09fa37bceab20e61812372c9f90bb10d265df83488b7f06d42df46dd8c1e1b721a4c5131d7a1bdc14242cb96ae0d24165406796a227e4033421387f640440118a630425172e43a827f8b52172c13f46dd8e2a) (q (ReplayFast.packedGroup 6 0x2d541498d69186e10f40228a81019a24243578e590cd1053e20c8e9104fe3af465e8f0d1e1e21f44e481d71d1e125470b810080933d9c5b18049029e2d8405c81b5003a2a94209850909c2134c1958ce5051a3be46e582b71ad23b9400e8e0f01f628545b18b6108261e040da850909c2134c4848e5919ea1a3c17e87df19e2386c0e88291053a27ac791858f109a0fc40bf8eab1ef2057474b8f6f03262d8c2c78b61109a104c7bc830b1232120c0948e8f0309064e6f18c8d0cbe1064748827f1d7a32f43a48079192e140c48c8d16830b137425d81799d2232f41a4415d96c224a448e892710761dac47180f71dfe190468b414f96c60fb457c8a1516c214240248ee5017206d45ac8b1d16be104c27082f309a630f44848f151cb2372c0a78b6301f62d7c1f8801d1c1e0a4c1488de116b22b3c5a58d7d0b620bf43a98e1b03be2c7450a8eab16c62d842848f79036a104c426878109c2163c18584d31e463d9c48c8909090639647478cf50fbe32347a69073152a02840808fa51a1a2b6474b810d1941053e1c280a90339050e58e87fb200104a6243848912c608da086cb5911fa2024447879b0e461694739410987da3afc7a883350e65012607d804915fa3372069cd4d09cd01366a688e8809301245aa804d1b7e0152026c04916aa03ec57e80d3009a2b9a069cb63036a03ec5b0850901a600745b181b5056e10ac2848b1d16b208a40848aa5085104265b181b50999034e78184210999015637286830f8501365b180fb02960fb450a857116c22d640bf858b0b1e142457e80b9056e06d461b89b70e821a04471848b009a0984113822901520e140798be70d5e14f41de84d30c7e124c0a18e95028212341a182d102123622026c57116b205fc57e81930356090c0a1809d0f8a14f40b789850006362c2dd404981f62bf45b1801d19c233745b0909f0ae23794210858b0b1e0a4c05c830b16b21a04245804913f217643a286830d0e24242f24049808a2f9a006c9f50f8d001e5b1800716a22d5c02a80490b222c6419184210afa29045af832f09c20bcc60b850b001a144428488e1029e285444287c30baa39ac22b84ef04ae3c54033400d96c601242c8800716ae0c8c2108b510afa0cbc5af84e1182e2904026800d1cce034a085c5c10e09019e499856d0cc625f43cc8500801b001c5b180490b220c8c5a8857d110a042c5ac80670562001c5b180490b222d5c1918b5f009a10845a8857d065e138460b8a41021a001c5b180490b220c8c5af804d08422d442be832f09c2305c52080d3000e2d8c024859116ae0c8c5af84e116a215f4026805505e605740c284a51d2e33cc3478dcb05fa0c3467883db16fe378c646858f0b160cbc2108c1709fe2d640bc85430e16019c0858d0b096e3ddc5688f6716323c8c0068ee5213e115c09481c508da217c8378e0f0ee618047d28196821b2d5443880d316c601242c8800716ae0c8c2108b510afa0cbc5af84e1182e015417986310fea26ec1f78cc7013a0e0c1b183671e2a0434773419784d604020c2cb630092001c2c8832316be2d442be832f009a10842708c171482034c74b8cf30d1e372c17e830d19e20f6c5bf810b1a1636445a886f91b9e33dc3f2870b1bc611b45b180490b22001c5ab832316be13842be804d00aa0bcc0ae84b71eee2b44210832f182e3d9c58c8f23001a3b9484f8cc71e2a0ff40e2887110be1f5477c8d7f07be383c6fc84dd0ca218742ce87731d2211ec2e083110e0905e61a983e71cad042e0038b63009216445ab832316be01342108b510afa0cbc2708c17148216540694067800e2d8c024859116ae0c8c5af804d08422d442be832f09c2305c5208b530b2a034a026ccf30d1e372c17e830d19e22d8c0248591000e2d5c191842116a215f41978b5f09c2305c285805505e63d9c5208b191e46003477283db1d5623840a78a15110a1f0c2e785d51cd6115c74b82571cce16542778a4b1e2a11940e6845316fe15b43318de31a163a344738e7f1fe22e4c2808c8d08da150c8378f6f009a060a024c00700922d445ab8e6700ce036437340678092001c397806716be12dc2cc404980ce2d8c5af85bf000e2d440cb857d110a01540338b63064e06145a980070092065c7918f6716be13843b68b510afa33cc3478dcb05fa0c3467883db1bc632340bc84370c2a189c6be8d9116aa2be42ac873f16b20ac45ab8871096e3ddc568800d1dca3a5c3b98601021605e45aa805500ce2d8c1938007032e2d7c2708f1316ae2d4443882f31536299c07b8cc709c9042e104810104d60b2c2c0810a8413001c7c48f8b11ce129c10941c596c60c9c5a8863106d226ea0cbc00700920c8a0c2cb5716a2001c2ca818501b21b9a0c2c0490646001a0c1cd0d020105e60338049000e22fc191410188ee0612069cb63064e001c5a88a1501b23ea40958369110a27a46b3406780ce2d8c5af84e100922d5c0038b510e5e2b0c3528e6701b209e437383ad0022122422b406796a2019c4848c0480cf019c0248007032e0c8a033cb5100ce242460240678092001c03384210645019e7918b5901a63d9c679868f1b960bf41868cf100920aec0038ac31b22040468580d902f23ddc6f1805516be0bcc5b184e111c23aac58c800d1dca0f6c5ab8b511a562d546be887115f20b4c2ac81df152a) (ReplayFast.packedGroup 6 0x2d7405c80c916c2035450241c3877e2d5206acb6109860ac447080d916320aec5618afd0b221efc06d822b1b2e14ec59885610c6a070c6c9843916be03dc17480d509c22f6c29990a108621b044be8649116103265b088e101b22c6402482bb15862bf45b18b590e5e00841e7909f16be1c6432a88b10842138415a80c90d8234b442d8b55035e23b20cacb63034e065419f43bf81722d8c1df8b6305422814210833e877f2d646e98a04877b2d541498dfd14be1a7a092c3850e6d015e02b8b7c809f048c02781248753048c31d89bd008201920dcc3f509e616240dc439d8faa01921c8cb5f0aae398c5d7842285fb3d3424e82fd1e990e0e3d885fe86cb378c5ac8d9116aa35f407d87db10690d8e834897085fb1a3417e86d4855b0ab45ae43538caa330a063c5911386031a1a7ce0f1f4a372c56c40c381862d721a4cde306910d365a98d0b1a9e2ada1a4cdcb19190d162b086ae8687069c2c8833f017a280a19fc59109610cd63068d22863f2d7457e86a30e1227d42c88dd3027a2d5425e885d0dfa0e743988f3b0e1a18d44d142af96aa17cc3d88c9f055d0c763ed868c8637092440d83fe802f39a400b43159dca0332157c2af16a90b462578ff91d7a0c7c7d58f010b5219ec16842df861a36446e782de8627285447e89f513d50c466c882d70ca10bf63c68ede85d7342c3f18d9120b20b7a173cb5f1ece21340ae42df8cba355480442d79b221f6c236878d0e850b4e2d482d199fa13dc7c6861305090b3e5a98a1f20f50b3617c82e505be223c33b42cb8a3e176a15bc653191d0abe2f98770855b27d446142a5911e3492026c9f511f60132146ca1511fa238456188fb11522c6406c90670a761b041b088b081ff25442388344815b22a44fa80ff18e60d9405641ef95fa18ec2e181ee81773d8405d8c7685032d6458d88fd00b628544708ac30caa22c483380c90d81092e0fd85a6836306ec6c98aff00020bac0d880ac84333af42e0871480eb2d8458c8ac311c201d41a7872504f10826808847108f507d614981a718ee003c143841d1465077e2ab866713a907263978b1d142a036456188e110fe10c437381f4836b36445aa8d7d15f20ab456c417f9f5607220a7c72f10fe016c2cc40fb8fc636445aa8d7d15f21f6c804404996be03ec0248b5d029e28145b0414f841205fc74b80fb00922d74791814f16b20abc6f18ee316c606d400e8e0f0a1221341098909065a0cac09d8ce51ad2372c6be85b10d760bf477c8ac5180a33d42fe8d8d191a386c0ef865f09ba32f475e8a051ef205747b3420996c603ec0248b5d15fa06d425b8d4b16c2108457441b7997a066675e815c82ff01240068b5c82bb3a4413f414f81f601245ae8afd061504ee05c869905ce2d4a086c87f00b502ee21084130175016e06c86e680932d8c02d8b5f0092066400e8293021a08245b086af067d012600e8e0f02ba012468488ef1afa041c3748d8d1c3608245b08b5f109a2d8c20983f11ece1aec6f1805b02fe0abc79185091ef206d407d83ed069a0bcc3c0821303be163c484832d06560cbc3a28ce50d32355c1488dcb191a053c0ae8de300923424083805b16c606d400e820916c214245af821301f61e046e58c8d16a628644848e5919ea0d343a2860b0b1e23bc35d8e0f0dd2363470d81df109a104c1f88f6702fe3c8c7bc8ab3123a2c8444a8ef911a6121409d84950c363d340eb414f9d2e3be40db8eab1c363dbc5b18919131a197c0a741b7836e15c43b28a96836f427c5b1415d80b608245b08b63003a2d7c0ae829303320cfc08686ae82bb2d7c5b181b504122d8428482130656016c1968ce500922d4c1a68a1f12121e042c784e105e60fb4209817f003a195c5cd8745163e1a6424184811aae0a741488ccf036e01041c8815d1a1d043605e831280b704341f680fb16b22d8c1048b610a1201245a981b516be104c17984e104262834484832b0672128c58e865706163cf40a58201187a24642b384091e2a14bc405805b13cd04365ac804916a62c740868b5f041212dc5b042138c0e2d8a104c04916a603ec58c88e101b20d3c14042059a121f6c67a8b53129e1f2c39582051f49066620f8198840b34245a98ad9143a08120ebceab20e605e47728ac513ea102c74b8e911a1a09fc4a884af1d7905e67559073152a028420c81e502f106de5b184130b1e138417983ed07e203ec58e814b061630f453a89190122325c1ec83c883573ddc08041978e0a183c7bb884d0b95019e6be85b116aa2a5425d8f4d0046298c0db8c8c809302e415b8b6301f60074024806716aa35a45af8197044e08a40d58aae832f012407d819716b10676834886b1341019e02480b916c606d407d8b19033a075c33f8ac3142a2384415825906460a04210836116be337461e888d04121384179832f12320d5478a84d308ca019a104caf115ee130c4708a15125a321c47e860d0f3a1e14464883b0dea0484377886d0f1d075e5b180fb009206d419184211a962d7a0e2ce67059d06ae50a80d910562bec1b08280833b012407d8b59032f03642cb41939d1e0f847a8418596be0bcc6c18e8f0ab63c52024c04916c62d840da834d16bd0466494891313d503367b782db1a1a10640808e91003629e408c827e80932d8c5b0850901720adc0da801d142a03340248b5e819b))) (q (ReplayFast.packedGroup 6 0x2245b18b5d15fa030c00680490c1603540728fa903e6287c0738f350a16106c26684e115920cac6c981bb146603a470780c91b2213d46be8ac71ef2378c2aa817502fe3d9c7918ee31c1e03240248d9116ba00347d481f319ea0c3415e8e1b15f235f44b981b3152a01645d28a2116523a440ea41c7931611d451a84c500d5065611582b114b605ba0c8c4cd1216142c4848c4a83133be40f64131845610ac158836a8113000c3d887ab030211f454b8481090628d412d82a7011204c42db417f9b9608120baca331f522d74072822b0092182c6268a1f15fa0ac404d8ead16621ab40c085cd0f5e03ac3b08d510a76233c41d839f1a7612fc274895915be1fac3eb89f70b0503ae00281f3143e1fa41848fe1008215d40b786cf1ad503a62b581b9083608ac02487ad0f560604216847d052e0a24159813502e9039e5618d7b14f61e82072c3cf16c103560068b5d18e61d2c6cb8b63001a287c3058c8f1f5240cc5b08413099a142c16340c996ba2bf4605804916c62d740068b5f15fa030c3058a1f204e223c1db8b6101aa138406483830f622b243d589090e52128c0cd40c980920a945ae8a1f019103565b1841309c2323c0d780d500020cb467240d596c6104c6cb874b191e13342158fa90a16208469182b10f22233c60588050e461aca064c657163a330a061c049001a2d6450f8b5d204e030c2518c8e81870a945a28657163a0c947d48cc30946066a02acb63034e0fa45b08413099a13d42d08821128a1e4424b872306dd013e47e901a801b2d745a9800d009e2d5406a404f80922be45ae8ac516c600341938ad11b22342c31987e316a6353c57e8ee31c1e01645af8f67096e138402a8b611eee35f43ed83471c3603245d38dcb0d1a1cfc02780e701ca00345af84b7018503966f18ef909ba3c8c7488d910fb62be43f1868d0c660d1c70d88a916ba2b14771815d177e3af40728cbd19ea1dcc69e8e97116e23f41b140e796ba0ea40e340c3829e2d82027c0591c1e012457c8d0b0fc636443198b5d16a600345af80551afa1f6c1a38e1b16c603246e5868d0e7e0ac45d384b71eee2d842708f67158a0c9c56880b91a9e2bf47718f230b22106c0dc8f5f1abe06bc286804f16be003425b814f16c1013e6f18ef909ba3a44061804f16a5030e5df80e519ea34f44fc8b69018603a4075892306b503966c887db15f21f8c3468633068e386c5ae8ac51dc63c8c25a80e50a623c0425d8b671d0a3af40bf40e59b222be425a87db0fc61a345ae8ee3202211ec2ce81891d2d03265ae8b53001a2d7c25b80b9019103565af8055896e0efc5b0400d96c601545aa84eb008a361c07b80491b22342c6bf87db16a602e40e18b5d158a035431987e31a9e3b8c7078f2316be3d9c4268dcb19e2074470d80e7067a163c2c5800d140a052c1e08e971ef20e5c54a80e481cf02e45aa81c315fa0c2c5ac40e5a0ea2ca40cc40558422012468587e31b2218cc7078b53032a372c67881d116ba2b1406a8d4f1dc63c8c0068a0502963a5c7bc8de3191a197c59482e71d7a41d40b58dcf19ea36fc02a408596ba2bf431e8997137e27e45b488711a7a02e419e8b5f09c2104c0c88b051f9e329c2f48003057e121c29e8fe101ca0384073808501123ab414382271b2e364c35780c312463862140cf671e463a4457c8b5d158a3b8c25a83fb20ea3af41738f790dba3a145a483d50016062619d828d031108467078b5316c6065415880d5017216443df8d5f0d962d8c2c88b53056202e41158b31084e372c5ae8afd16be3d9c270828116ba2b140248d0b0fc636443198dcb19e207447718e1b15f22d4c5b18dd31afa1f6c3468a9516523c8c7b38e9116be13842c882b1017208ac5988d97084e353c57e8c0b19b6084458e8a150e5e22a406d80d908620d4c29d42119ef2075425a8cf513f218f44cb8b6901ca064437089bf04210a061408f7907b233d44fc863d132e2da407289bf057d0f665ae8ac50092342c3f18d910c6633c40e88ee31c362be45a98b631ba635f43ed868d152a2ca47918e911a9e12d40ea43cf9152036c06c853a85930b2466142bf96ba18f45af8afd0322084461f428196c622a406d84c301b208ec29d83450941084665390a71b71075642683fb20ea3af45ba8fab0b5213dc14286131f1a33f47428ef91e01065602c8e0f0092364468586330ea6386c5d28b5916ba2b3c6f08ac501aa1f8c5a98d4f1dc63c8c6e58c8d1e9a2a5459481d516ba2b1402c8e0f0092364468586330ea6386c5d28ee316b22b3c3f18de11b9632347a68a9516522bf45b18b1d213e2be406a8b530172353c79181951afa1f6c56c8fa507f641d475e866105022d645678dcb1bc22be46c887db15b23e9458e83251d562d7457e83d519ea36fc07e863d0b8e0844407879685032d7c7b3884d16ea0f3a0eac2bf050233d42368fa503a90a065ae8d3d1b7e03f42e388bc83ab3d9c7488b5d16b20afc57e8b63163a427c1928ac51d563b8c1fd90751d7a0b9c7bc86dd050229cc7428e9712c607545a443d387ba15fc5e3862509ee0a142198612879f21345ae8ac51dc62d24742860f0b5213dc14286131f1a15743218ef9168d0f066e58b5d15fa06a43468cf519ae33dc4fc863d1fb2123a19fcf7905cd070e5b18591032903565a98b5d16c2070c0248b5316c6) (q (ReplayFast.packedGroup 6 0x1c52044cb5d0c760e942dd89ef13ee20c438888590812266a042c00300ce0ad40068a1f01862d7457e8b630456106c21581bb010a1c34020408596ba003400181f319ea287c0f78e97112602144718914810b3de47918ee31c1e03240248d91061a0af470d82f505ba1c6c5b18067056a030c115842b034e0d247a68a9500b22e94755907316ba2be46f18d7d12e60b941a7901304da28841fd90751d7a2c0420a8d831ff22d2474283d30c863be45a340418082039c4718914808328cc59889648007019c15a80d516c61384064800d00923aac0618b5d15fa3b8c70780591e4636440448b611ef2104c03981a7037635f402085b1121223f47d48adb15923a5c15e83490cbe386c5d280030376069c5b0841309c2287c115856b02de03d2001c0851d5623f474b80491b222d8c0d38d7d0b622b6c15e8e1b1ede01645d28fa9121206f40448b6108263de42708af916ba2bf4791827304be33946df82e919ea2a8c4b981b31a1a09b400181311d7a0b9a042c09f05f20b8c5108b2905ce3af40988365106a34244b9808519e9027e0248ac9143e32ac07a899b0ae2102476b404196c6030c03382b50092003406a808916c2104c03981a70192383c0208b5d03e633d40248d91061a0af470d8af91afa25cc0d98ee3152a01645d280891ef22d847918ef9158a137465e8ebd05cd000e5b08a1f0c1632ac4cd81f70e3e10242aa8ed7000615b42b888e305f628d404f80a70b6d05be17182f902de320c52d8adf0e2d03d6386804915922d843058cab133607dc38f82430aaa000c51a82fb11c615b44a18aa306420ba43ba8a33166103ae0dd81bd09c2287c305822919ca1abc00082e91a9a14ec3af8d6b15de3542039cb6312160634215404196ba00340f9804901aa022403382b516c613840648a1f0c16030c115842b0376010455e8ac90efe1e541958a33166201cc38b870d15be1fac0f889e112f21b344d74073801a2d740398a1f02de1b342734073818608ac5b182b503760cac5198289001a2d740398881112e2bf414b882d0d921faa039cee31c1e01246c88b5d001a07cc67a830d057a386c57c8b63034e35f44b981b3152a02245b080c300b22e942098f7909c2378c50f8f230aaa000c0cd8ef9158a236426e8cbd10763d9c75e8661064207543ba834f01ee17a48224041845610ac0dd8b610ad606e420989451282238c24b85c5195607dc17d8243150611d42418a350a0a010409a80e71b2628cc0398c691c3e03d2073c16905d2291a044ca1f0c1622a45618a651f520b644a0819b1169019e06a8b6309c2003450f80490c162d7457e808900ce15842e1863502ea2d84209819103761abc56487a51956086c69d84731329019e04480d516c61384006804916ba019c4848fa915921e84204871080cf012400680c301ce03ac7bc8b6116ba0b9416e8a2105ea1c6c04480c91bc6287c3058af915fa3b8c5b18e0f00b23c8c6c881f319ea0c3415e8e1b174a019c2b3817f034e35f41a489731e9a0d3c54a83fb165241d475e82e682ff2d8c209890b1d8a0cb419580bd06960daa033c0591c1e03240248d9116ba00340f98cf5061a0af470d8ba50186039c0758f7905ca0b7451082f50e3602246f18af91dc62d8c79181ef1d2e019c0d38d7d069225cc7a6865f069e2ca477c871c80cf3aac70780c90092364418682bd1c36039c0068b5d03de3a5c7b78059174a2d8c06180eb16c2104c17282dd14420bd438d878d0112378c771890b065a0cac672842b0496372c1588d7d0692019c6848f4d16520a020baca0516b903ae4498b5c81cf0224024800d0c1603545b184e10192287c57c8b5d1dc6383c02c8d9101ce2d842098191034e35f42d88adb057a386c5d280eb159224240f98cf512e606cc54a8b611ef22d747718f231df22b1426e8cbd1d7a0b9a098cb5d05f20b8c5108a631dc641d480882ad15c503ae50f860b16ba1e846258fa908121c42074c4b31285039e4548ac301cb3ea46254089801a2d746398b6316ba003406180d501ca182c50f8afd01ce22a4044863b026203a40c0871715be33fa074c57b0ad6106c50f8b5d137a306c4ca8db305ee071c47189148113016470780c9009236445b1841b0ace0d0c6be85b115b60af470d8ba50692030c2b5800d0c1603542708a1f1d562d747718f230112242447e8ac91d2e1e841c1840f0cbe28842aa8e8d1652065468483651a1a404483a8ebd11523de44268f231ece3a445df8fab0b5213dc14286131f1a33f47428ef91e0102265b18049001a182c50f80d50836064402c8e0f019236442b383431afa16c456d82bd1c362e9438688a9018615ac0dc822b09c2378c57c8b5d15fa3b8c0f98f3519ea142c564897306561abc0d98a33152a03a40448a210aaa2ca40ba8a3304560ac404d8ead166203aa0bacb5d03e63de40248ee31e4636447b38e9102fe0752073cb6316ba003406180d501ca2134024860b0192378c50f8af915fa3b8c70780591e4636447d481f319ea0c3415e8e1b174a039c7bc817505ca0b7417a81ef14421c6c74b8131034e35f41a48973069e3d3432f83fb165241d475e8661177e062481e85a909ee0a143098f8d19fa3d9a0bac049001a287c06a8b6316ba030c0728fa901ce03240f9856b0372106c115860b09c23cd42858ac9099a0cac0dd8d931466) (ReplayFast.packedGroup 6 0x244059812f01f1004e5af82f306ae19940ad81eb042a05042268d648003011400183ed000202e405e8699017e2d4c009832f16c5004e5af8b6309d62bcc033850b182d00065b1800d001201340d3804500060fb47078b5f0002004c000860b16be011400183ed1586019c484893e80272d847bc80551b962d7c7728b6309d6011414983ed00922424196832b002634240368d211cfe35dc62d803a80db01b40d28c050cd10156788850b00cd00ee33484168003000c5af8b63001a162c0d384eb008a0a4c1f68b530002104c0098f110fde1dbc7aa80f10076167a000c00307da0a4c0228b5316be2d8c006858b0b1e00240d384eb16c200045a98b63065a0cac02a8b61029e2d62000c7ef06ae01cc66f8229044e0aec000407396c2053c5ac406d9b2218cc3f18cf11c3607445af884d1ece3aac7918b591bc22b3c6468f4d20e62a540508fa508da301467a401389d60fb414980450e662424196832b00ca004c20b8c051ea9019648486af180a19a2000c3ed00021084191400192ae23f45618b63182e08e403688fd00020192036c52f104a3d1446d806599ba067448c838101e101566728cde8077156c0bd400d96c6069c275804500060fb45af800d064e27642ef807f001e0d5c20e85a706ce07f4412400d96be2d8c0d384eb008a0a4c00183ed009213d4036860b143e019c484832d065639cc4a08497001a02e405e869900ca06840aa81eb00aa0cb430583b700762d6202acb61034a2d644478054801b0124036860b16be13d450f800307da01140338909128239cc24b8b6307e20bcc0d384eb05260cf469682b500e62d8420989df099a1414006804505260fb4399810514a62624414400d810a2d7c2758045001a03c409a82b8810b19f40ec882880e72d6458d872f18c20edc08b81e280db2d7c02484f516c6069c275804505262d4c05c8549067a0ad45ac808500b2383c5b181a700923644685863316a61f8c5608e1b174a02e419e8b59159e37842a482b50386000c1498b5f09ea3aac1798f67009a3b942758f231b9632347a69073152a01b4209884d13be1334084808916c62d7c209807281133a5c68681011ef2073448c82b91d8a15840088a7714e6417c1d6408597ca133c5b0842116361cbc1be860306fe1e44527407396b22c7472e832503f101be209846512323372036cb59029e2d82026c00300922d7c026806d096e3d845028b6080db2d7c02283ed16c6287c0368eeb00de011414983ed1212131c09d803101dd01be0398c1280db2d7c5b181a7008a0a4c1f684f500ce24240428b5f09ea2d8c1f882f3034e13ac022829307da24240f98e73001a107c0aa808f099a00c43bc81eb04ea429413480ef02821ed4036815709e208844fa82251f7212b41c78967072601bc3ee82c4810b07cc0d0800c809b000c5af8b63008a0a4c1f68b53077e2d840268313182501fe5b180bb03ea2d62039c8fd2035019e609835711fa255c739404d96be104c4848031180a1a42018cb5f05e613ac04683c700621aba01dcac312120cac3768ce505160ad41f2836e801b0cac02286af00fe169a001c00316aa2d7c0d0803b05262d8c0d381031afe00345ae8e0f00b20124033857b1ea2013425b8a0516c101366c88dcb0bc22d747558a1f17263bac67a830d12e633c470d8b5d1e4628145b08f79009e3a5c7b7804c80cf000c5aa8b5f034200ec024829316c6069c081800d1c1e019c25b8b61140a2d72033cd911b9617845aa8d7f16ba287c7758cf5061a25cc67881d11c363aac7718b5d1e4628145b08f79009e3a5c7b7804d0046298c7a58495201a3a04455868d08a23434594814b05ce378c75e84df20e901965b180bd017e1a9a026cb5f109a3d9c5ae804d1a1a1a343228f4d191a052c6f1403b96c6106c1a1400396ba2d8c01d800900062d7c25b8a0516c1013677184bb16ba09b4808815d158a32e2020c4e1064e0ba4073835f154500ee01d800316ba2d7c25b8a0516c100ee006800316ba2d7c5b1832709c212dc20d8f5f16c227641bd8369115201340de80e715463e6c17b856101b204aa001c00d143e2d740018b63001201243058afd16be138401d8909120a1c44210909f182e142c6398b11162e3ea46478409043e35c44cd87b30f5a1b2436086c3126218ec65588d301d100ee5b180491b22003450f8b5d00063bac67a86b7061a00240618ee31c1e3c8c80d8e9700762d847bc8dcb19e207440208b5d00062d8c004814a8083378c646865f158a2ca41738ebd1df232f201dca1f1b5622a481980d280072d7c0068b5d18e601240068067112e0ad406a8b6309c2287c0618b5d15fa000c01d89091f522b242b388a90e1a2d84044841315fa08ac020403b80060bd416e871b16ba0b945108067056a03246f1800d00923aac0618af91dc62d8c70780591e4636440f98cf5061a0af470d8ba5010a00ec4548b611ef2104c03981a71afa0d244b9834f1e9a0fec8098a9520e641d41368ebd16021c547428ef91e0100ee04280591c1e03240248d9116ba00340f98cf5061a0af470d8ba500060bd416e871b05ca288431d8067056a03545b18de301862be457e8ee31e4607bc74b809f16c61384114822701d616ec3578ec5080a2bcc01d8064813f10ac0d38d7d069225cc1a78f4d0cbe0fec59490751d7a2c0483f8f790312))))) (q (q (q (ReplayFast.packedGroup 6 0x182c1f58ef900da37dc6fc833b092a20cc43c865a813f342c3ed83651df201b404f81d705c61f1c035825281672d841918cdd198e10843b689190c823c5411a85170a3214740b2857702c602c4025826f0ae5029e0248d911afa16c45aa8af90a560af470d8de316a6342430587db06ca02840248b5f0c16372c1488059174a2d8c27083f105e628541f68413042601bc285808707ae3de41f58ef9013d02865b082bb0cfe2b0c16c88ca813f2f445af884d1ece2d8c79181d700da1f1c24a838d04ad023e33f88a901b6232a039cb1d142a234c03982071f5101365a9860b142a01340cf82ce811322a4465408796be1f744978abe810b3d9c5af8b611ef221340bc859305cd020e77c8b1d1ece2d7c69281c900fe2b9403c8cab0b9a1ca43fc88050b7625ec041811280ff2d844268f7916c62bf448c8ee500fd020e29d8a43130a03f41658a4480f3193c118811280ef068c649407391a63112036ceab1e463d3483986f705ce3af465e85f512a23e9468681b51d2d015674b8314809b193452b89b08047242483f8b61143e182c5b1832d0d5e10a42b384cd0a160b1c6a683d1056e143a006c00d16c60cac1968909000235f45aa80031c1e01246c88b5f1ece01545d98d97037613246c98023011a2d7c1798b63065a2f344848b5507da01241528b1d187a3c54599806d076e2d84447804d03be16aa036c14b079225fc19c402396b2339477c832f0e8a301483f8cf516c23de44b9884d03be01b40248d91000235f42d88b5515f214ac70781b300b20af470d8ba500062d6477c8de31e460ac436786c7010e2cc40418dcb03ae05e4011801b14f2298c772898d1fc2263c3f08d9e80db372c036405580062d7c0068909000235f45aa8e0f0092364403980770092000c0008b55001a2d7c03982f31ece287c5b18bcd12123aac6c88d7d0b622be429586f11c1e01647918acf076e2d847bc8413109a052c58e86570e8a30147728ae7187a0b3467a86411e2a360c6de897301ee2e4c1a38e1b00f202145b1832b065a3aac5aa8af91c1e3c8c02a8dcb053a1a340339073152a3a5c0c140859a1200dc8398a950142372c25a40799d5637848048f4d1b9641cc54a8a69014101de3a28c0520fe33d45b08f7912e6213403b80491b2200046be85b116aa2be42958e0f03662d7c4268b630826016415e8e1b174a378c5ac800307e20bcc7b3832b065a2f34791834b00aa163c6e582911df2085c0eb40779df2372c036cd091d5601246c885b115f214ac15e8e1b19ea25cc0d9907300b22e946f18b591ece3c8c10281d702f217d4809802314c63b9423b902300d901ce3058b63065a24242c88899083613342858791009a2d64197893f058e2d846a6856703bd013639484a30401003602c8e0f009200045aa8af91b2235f42d8852b0de2342c3ed83471c362e945a98d4f16c60cac4848eab00063c8c5af8f67001a13246c98079009a15847b38b5f00b201245aa8af91b2235f42d8852b0de2342c3ed83471c362e945a98d4f12122d8c791814b163a3cf46028ee515ce016c67a891916c23de401b8ef9109a01fa026cb591bc60d948398dcb1df2301467a85e30bea404c23b8e9100da3b941fd85bd1e023af40cb85c11d0a01dc1ea400d9ece2d7c02c8e0f009200045aa8af91b2235f42d8852b0de2342c3ed83471c362e945a98d4f12123aac791800d00e62d8c02684c70b1e00340018b5f07e20bcc7b380591c1e01240008b5515f236446be85b10a561bc468587db068e386c5d28b531a9e2f344848eab07da3c8c042829d0522372c346907302962c741858a150e8a301461e8ee50c8233d478a8a9501ee12d480983fb08ee16f47488ebd032e17040338e9703263fe2042cacf16c60134263800d00062d7c1798f6700b2383c024800116aa2be46c88d7d0b6214ac3788d0b0fb60d1c70d8ba516a6353c195832d179a242475583ed1e4601546f080fb1e9a41cc0a58b1d180a30f47728cf5070a02a478a8a95164a3d440918737202606aa039cb591bc60d948398dcb142a301467a84b50bea404c23b8e9100da3b941fd85bd1d7a065c2e083d5001637dc6fc833b1fe22acc4198b3d18aa01ca03fc1290dee2a540db40798656364c04681bb065a0fb422580c70cce025476c8b5911d626fc04e8a151d6901ce7bc810080db1f6c6f18ad91e4628141898b611ef23a5c17382d50aa1019e08c89270ed50156672902a809b00340018b5f05e63d9c02c8e0f009200045aa8af91b2235f42d8852b0de2342c3ed83471c362e945a98d4f16c60cac1968bcd12123aac791834b16b2378456780fb1e9a41cc6e58ad91f4a17d480984771d22052c58e8f3d180a3b9461e842119ea0fec59984cd055616f40e6821880770cfc5b0400d96c6000c5af83f11ece0164707804900022d5457c8d911afa16c429586f11a161f6c1a38e1b174a2d4c195832d179a24247558f230b22106c2d18283069613347d08dcb123e3fbc15a82c316b237842858235039a1a345678ad900f241cc7d285f5202611dc7488ef9163a397465e832512da21e40c28ebd11c23a5c7d58b61178e2134168400180062d8c000800d01721a645a98327008a0fb45af8db71825007e0f18327047e03c2006cb630002069c275832700060a4c026800d0b1e162c009c04507da2d7c0098357003e) (ReplayFast.packedGroup 6 0x20fc15a852d009a39c43298c8f01c900865a98b630656364c67280210855004600180490002003405c8d091c1e0d945aa8d7d0021008615a802280232d8c27082f31d56012457c8d910b6214ac37880b91a121f6c1a38e1b20e601645d28b53143e1a6419789e11b6e24144838e97019e391c6868cf50196347c11e8477002222a446540119b96378c55b8f2305aa16f475e8f2300750036006800116aa000c1f68b63009228545af82f309c2027c5d98d97037a06ec56480111ebe106c3338fa1046a00842ab84e100922b241f882f307da08ac4ea8a2b16c202cc2b8856904b22ad45a980c3013a0e041588ccc80432d6458e88ed064a018430480210836118422f80e7073100865b082bb0cda0db4010401180ba01bc024800116aa2d8c5af84e1001a027c5d98ac91b2e01744768b1d159e000c1798d911afa16c457c852b0de2383c2098c1700be2d4c68587db068e386c00880591c1e01240008b5515f236446be85b10a561bc45b18003001a2d7c17984e1013e2ecc564805d1b2e23b402f8d0b0fb60d1c70d8ba516a6104c60b8a151e46050c6e5868d00da2384454887f028a01cc04140119bc20c9407d8f4d00aa043423289190021015677c8059174a2d7c4268f671d563c8c7bc8055009223b4649806c80df053c5b0406d9df201645d28b5f109a2d8c2098b1d09c20bcc7b38eab07da3c8c7bc807f00f216ec2d6806d00ab0be409f887900a901b65af8413009223b41f8853f0aaa122466d8449166621c42ad817b01e5018647683eb088e14fa02fcb1d0092365c50a83ed0c16195c4478fb507d614b433b8d4d0dbe100c325405d96c62d7c270800d0092027c5d98ac9037a365c00183f105e63d9c7558d91000235f42d88b5515f214ac1f68e0f00b23c8c5ac8de3057a386c5d2809900b2383c0248d91000235f42d88b5515f214ac15e8e1b174a378c5ac8b6316be1384006809f17662b240dd81bd00060fc41798eab07da3c8c209884d182e3be4282806f0562372c02e8b63013e2d7c270800d17662b240008b550c1614b4044800316c62d7c270800d0092027c5d98ac900022d545ac806f1b963be47078d911afa16c457c852b057a386c1a48de31ef201b202ecd0b0fb60d9456c90730142017458c88e109862ad4235846f08ca031411d877912322ccc12f8ce502c62b942ad8c2d02da016c0bd83b100c20d841e680f3110a017a02eceab20e63d9c7bc808502f20174302409996c23ddc15d8b1911c202cc5a98d0b0562130c3ed83651b962b6483980bb182e3be412c80c30c1a180c3bd8099118a39e41608f4b0236028424f8479036d030e4708a1507d629944fe8500817728541768af30ac23ea41ca40b396c2238415d8a150c16051c16c8d4d07d623c4280864713f9028675585f51f4a37dc6fc833b0ece20cc0c2887909f501b61f68b6316be138450a82f30092182c1f58413182e213402c8ba507e23d9c7558f23014e3a5c12b806d05221d9c08e8f4d019a3b947758d47070a292a037c0491c1e000c0008b551afa027c6cb8b6316be13840068bb3159201646c885b115f214ac15e8e1b174a104c60b8ef916a634241b283ed142a0bcc30583eb1d5636442d88af90a560af470d90730c1614b45af884d1ece28545b18f2300de029c7bc8e97019a34347728eeb158a31cc3888cf50dee034c01d84091d7a02cc4cd40898cfe022204fcb5f001a2d8c04f85910f3d027e04f80a1009200045aa800d16be027c58e8b6309c2000c1798f671d5636446be85b115f214ac3788e0f00b23c8c20982130616142c61e806f12323c5424489631b062e4c05d8b5f05e62c7461e8f1502960fb430580a7149602441e4897f0c9502ee68587db068e386c77c807f1b961a32050c14f16c1027e5b18b5f09c200340018b59017601245b180011b2235f42d88b5515f214ac1a48b5916be138400182f3001a383c2c7809f01420ac4144822701862d8c6e58049001a2d7c7078003000236446be85b116aa2be42958059057a386c5d28de31ece3aac791884d042601bc7bc80c916c600345af821300922d647078003000236446be85b116aa2be42958349013e01bc7bc850b109a104c0508dcb00b20af470d8ba51bc613841f882f31ece285475583ed1e46182c1f580a71d2e01ac12b8ef900da1d9c08e8f4d019a3b947758d470249032668587db06ca2b648398ef902f23b9456283130dee3a5c0428d0d01fd030e5b0832319ba331c210876d1232190478a823502c6145c28d816681772b24485872d083a2d8415d80bb0cfe182c16c88ca81772d4c1a58b7d0802251a036cb6316be104c27082f3010e0f5c5e8838d092a01b2050cb530c1602847558e0f009236440008d7d0b622d5457c852b057a386c684836520e62d4c305800d16be000c5b18059174a13841798f67142a0fb4791884d042601bc2858f7907d614b40538e971a1a3be40668ee51dd62b14639871119ea1bdc0698c8f0076102475e87a7016732f43d686eb0479029e50a890f0f8d027e5b1858f00922d7c27082f304c2029c05980491b222d8c5af83f100b235f42d88b5515f214ac15e8e1b174a372c1488de316b213841798f6707da3c8c209884d042601bc04383d71ef22f4404f8bd116c62d7c0378f790a1636446be85b116aa2be429582bd1c36378c27082f3142a)) (q (ReplayFast.packedGroup 6 0x1fbc47e85ce809b38c419787ee80472d7c5b1802116b201240008de716a6374c5b081a700aa013414980b9160630dc0118ee300b2364468587e3057a2be467a90590fca2e946a78de305d62bf468b8ee10e223aac79180af158a3c8458b8e971ede018448485a10426163c2c584fd1df2137401d8ebd197a2a5425d8bd11cae017a030ca1500022d840108293008a01246f38b5301722c0c0118afd10ba1d344c38c1d0e8a2fec4fb8ccb0152029442c890d087228d42e689830302117422c847d10761f042858d3b196a155202fcdcb099501565b18507064e1e8a026cb5f0002379c5a980b9004201145ae829316c600b45ac8b6103f601943f788fd0b9d00865b08021096e2d7a010cb6116be21347bc8f671e46013402c80491b2235f42d88b5515f214ac37880011bce342c3ed8347160633d40ff8953174a3aac0108b59159e37841a6906f20e613b458e83251d1a3c8474b8d0d12a209b47488bbf16a6353c6e588cd1df20b42010c04d004200045aa885d009228bc276888315fa1d3450a8b1d181601543fd87f90591015652e8dc10e1a341445c88d912f20452010cb61009200045aa8de716a600840268b031b9601547718d911afa16c457c852b0de2342c3ed834719ea07fc4a98d4f1bc6020454a8b5f109a3d9c02c8ba515fa3aac42e8f791e463c845628e97165234347488bbf00be1c4c77c8cbd1d7a3eac2d484f7050a184c7c68cfd03da3a144668f011f0a0f2a02fceab15f2378c0408d0d1dc62d844268f791b96259477c8cbd1d7a3eac2d484f7050a184c7c68cfd03da3a144668f01067605ca026ceab16c22d8c0108427009236446be85b116aa2be429586f10002379c68587db068e2d4c6a7885d0e9a3de402c8f2316ba3b942dc805516b237845678ec709da03ec67a8953069a2e948379073152a2d7c7b3884d0aae0bcc78f8d831b96233480983fb08ee16f47488ebd177e3eac2d484f7050a184c7c68cfd0b823fe40268e9680ab0fb45b184270b2200045aa8de716a602e4115856b056209dc5af81b909c2155c60482f302d2364c50a828f12161334762829112120cbc2858567010e017468288d91076054c1c983050e6d013610587c680432d8401084b716bd00860008b6116aa01540a580491bce2d4c5ac8b5f109a3d9c7558f211d2e2be46f18d911afa2c0c67a8d4f1a16020468685b10a561bc43ed834703fe254c7b78ac500b22e947bc8f231df20084302801b14f23a44129804d1b9623342fa405596c2015425b8b5e80ab017c77280491b2235f42d88b5515f214ac37880011bce342c3ed83471ef22d8402c8f231d5623f474b806100aa2d7a030cb591bc22b3c76380fb19ea2d7c7b3895310460d34426906f1df2033202ac00116aa379c5a982b100be23f474b8c2b12122d741f68b63017221745b083f109c2104c1798e4700d6095c60b84fd0a0a0154763889b0d6203846538463146a117c05580a303ba0e6a02fcb6100be12dc5af405f8002301402e8e9700a901763a28a1516aa21743a6820b123a152a02ac04900022d546f38b5300b236446be85b115f214ac3788d0b0fb60d1c67a81ff12a62e945af8b61109a3d9c7558ee51a9e3de479180811df20332011c6911eaa0f1c154400d848e005a001c4e116fa251c30680a68003000c011800d0092015458c800116b23b745a9832516be2d8c02b80b90e5e2c642c8832705e60fc427084b708363d7c06f8295121606bc27f850d0376199c02e80e7060e0de41ba8fa1070225f43c3831880bb2d8c2c8841b121606ec33384e10aae0bcc05c83ed0b463e6c046808b012a2102000c00116bd014627f850d06f20dd47b44001804608ac02a8b1916c61644006832700060bcc1f8841b1ebe242c27f850d037a06ec3338d2f00ba008c0018b630b220034193841b121606f40dd86671ebe13841158055163200045aa83ed00be02f447583c3015a014202fc1bd0376199c20d8d930362010202ecb53017209dc15880c71be60ca41838379079901560068b61096e2d7a011c00d004601545af84b7029d01560068b5f096e3ddc0018b63064e138417982951ece383c0248d91000235f42d88b5515f214ac15e8e1b1bc62d640118ad100b23c8c6e5805d1a162e9c3ed836502462b6439f805f00c2000c0068b5916be383c00080231ece015402e8f23009236446be85b116aa2be429582bd1c36342c1b28b63064e13841798295174e048c6e58de30fb62b6402c873f00be353c25b83f100de1db427f850d00da167467a857d110901be58c8a1511fa2b0c2cc855f156a238431c90670ed1018601080610a6101b61f682550ece41048228e571be6034420840619f4a094c50a88fd15861cea02fc4b71eee2d645b1832715a20fb47078e9704ae18048208515004101760018001001a008c5af84b716aa22a403a8b63064e0fb412b838b0c162b0c06c894d1195015625b8b5300ea2d8c19384e105e60c8c1b9876c804700345b084b716bd008677c8951095e11dc0cc4011814a3194130825d0ce500360069087001a02e45a9802100222d8c000808f16a90086024800300022d54006801116b22d842b58b5f045602f45b180bf1462164405c8c0d02d200840114011801a421c0088b5e809b09fc2c980cc804702e45a98a1f0c1602fc34c80bd1466364c67285670856) (q (ReplayFast.packedGroup 6 0xfb4005800116b6418461b8b5f10361fbc48480310db22d4c854804d0d2e39540148039131e1d12026c00116b62c2400590a9078a0cbc726404b96b61b643494047808e00045ad8b5510ba002c024c45b1409011e5b1800b1d2e00045ad80591c1a00745aa8e211b2235f42d88adb057a386c3858eab1ede1d3433a8d0b06ca34345a98d4f20c233d411e826d16c22bf468b8b5f109a3d9c7bc8ac5008e3be465e40478c3e2efc02380090a260a1452885a91f563c8c75e404796be13844a38b61109a3d9c7bc800116b6007402385131e461862023cb5f082613842ab85af14560874116908902c63a1c0df400b96c62d74005832707da011c5ae8b5f05e613843848cc70cf1011e0058b5d008e00345aa8a1b16bd011e005802c801b00045ad8b61186e141c19383ed0e9a21744398de7190a0ad477a8b5f0b660bcc035800c805b2d842e88b5e8017002c5b1402596b62a7433a400b80022d6c0058b5d16be0094016800b16be00940008b5b1c86054434d84d0805b2d543f78909004500960008b5b08b623ac14e885d13b62d5419586af189e3f1a011cbad105e016a009ce291bfa004a00fc00116b6379c00f87fe80172d8c5af8b5d00022d6c0058de70d2a01345aa400b96a6353c0008b5b003a36448308cf520b2342c5b08b5f0826285477c8eab1d2e383435b830d1b9633c470d8f6f03a221347918f791dca2d747b3802300161fbc40d81a91212343454a801908ee3d4474884af0e79002e6858ef91c1a33d435b8cf11c363b9474b8b551afa177471082030bee0fec6f18a951d2216f40058ebd0215008e5ae84e1128e0fb42b5800911d6240460686fb0721007e4848b728027024456a401196b62d543a687031df241842ee80690cc22efc2898f670ead00165a986950dad000e3cf8b62800300440008b6300060c9c002872116aa004c5b18011000200143908b5509d6069c1498103008a000c13e83ed003e2d7c2b781c51435004e5ae8a0505421084851400596c6000c1938011000a281400987832145004e5aa8b5f16c6000c0008de716a6015c0028afd002202dc62f82b516b2281411588a1064e09f4270841b03723d7c4ec84ff0a1a06ec009841b16a609dc19486671a5e0142009c0130002001457e8011016e28145ac800316c60c7c2fd40138e0e01046c9809b17161a2c6f9856306a100165ac8b5f16ba2d8c0018327000209f427083f10e12305c28680050526069c009400596c61384000801100062d741798709198e113c07b8327182e143427f8f151666091414a83f107da09f45aa8de70e9a21745a98ba705620e04138853d171612f42c287310316001404e85550f661ebc4b288270d42284437f400380222b0c5b18001163219fc4708a1516be1c2427080030e422d54751815b00422d7401180110002000c3908b6316aa2d7c2708ea302b6220c50a88e116ba00944f1802c80470bcc124893300590086117820c80070124000801100422d8c5af84e10e122854470867f16322b0c5ac800315fa281479088a102e202dc6e985610c5625741978b551216296442e8d931c320ba402383551fd215b46b6400380920004008802116c62d7c2708709142a238458c844315862d741f682f3187a000c599844f1e2a03dc32c88b90046114c0168b550e9a2174033804f172a037477b852300960154294855e80ab2d741f68cdd031e1504308404b809200045b1801111c228545af84e105e61c2458c8c3d1e2a2b0c59980210006008c229802d089e2d6402a8b5909860ac45618b6304c6099c132804b2142242c058834504f101560248011158600045af870905e6138458c8c3d166623842298a15089e03dc32c88b91e2a0fb401084c3056219fc221827d16aa1d3442e8067009e2e5406e8ef70a461ec402a86a10a4227cc41d83851212292a016c3ed008a00b457d804e80ab2c640b88cdd016e18ac11590a112f9013e1798dff1a1e2424612402396b22d8c232846708d2305c099804a80432d4c34a86d280232d7c02a804f16a602e45b1800116c2008c61b8b030042069c2758045052600448518591099a025c177833703d100460118afd1db6004202acb5f16c62d840118c370022008402a8bfb02961d1448490a280ab0124000802116c60044011874d009e2d4c05c8b61186e2c0c57e8883034e01141498ccb014a03c40548dc100c6057c3b185cd0fee3b8484f81b90a9e05ec266404f96c600040118b030042069c275804505261a546f3804f143e09f436c8a4f1bfa257401dc0a515a9008e0008021052601145b184eb034e00445ae802d004602e44418c5f149e37f41f6873300bd008e5b18021000200b44d3801196c2004425b8b5e80232d7c0008b6100420a4c5b181a7004601545ac8049008a293c2758dfd002202e46e980611dc6353c5818cf51afe378c02c8f231b222b147908a1500ca342c0bb85f9174a2a54594803b1d7a3be465e40658d2a1b644ae838680c30184008cb0316c613ac0228b5311fe1a540278a1f04fa0c0436c809d12ba16840088ad480ab2d740108293008a2d8c0d384eb004637f4527800100c22d4c459805480c32d8c01683ed008a0a4c05c873300bf13ac50a832f15f62b5202ac021000200b402281a709d62d4c13e80011c6218bc19783bc804b2d8c5ae802d008a0a4c01281fb00ca) (ReplayFast.packedGroup 6 0xc65618b590e5e220c316824500ed00965af8b63083600045ad8b591c422d5402284e111060fb460982f30aae00c47d0832b1a1e01c410e86a92152074c34580b515ae36143ae803309a9007e0008b5b00162d647108b55008a004c5af8b6316ba0fb4609890906560104011401380162d640008b5b00ae007c00580131212013c0098909004a2fec01d402580162d640098b6300022d6c0f08b6116be0094484801f1c422d5401a888309221a5c3a38ad7082601141dd8a49014a332c51a8063023a047c2a9854f157e011a02bcb530cae23fa027c00116b600b63ac85cf005a3412023ce6b024200045ad801d110614cc23e847f0302238c2e68a15093220ec69d8358804b007c5b08b6316be104c0008b5b00162d640098e2116aa2424441803121522b5c3ac8b09005a341200fcb5f16ba007c0098b6300022d6c00e832b00162d647108b550082418467a8eab1d2e38346c88b5f1b9617843a98e1b1ede01643858ee516c221347b38d7f1e4624247bc8acf1bc2353c3ff8d0b05d60b5c25c8f4d1f4a34344f684770b7a009200fc01f16a50096748802480832d741f68b5f11d6155c354403b942a27aa016cc1d16b2220c50a802d13d62b1c55e878b13ee2772016cb5911062854296861713d6180c3c489f700ee18b2009c013005900d60a58b5c802700045ad800b16b21a5401a8013134d00d60058b5d16b2409c0008b5b0d2a14d4273402d801600b45ac8b5300262d745b1800116b638845aa84eb008a220c2e98c1f109e38f46fe8e29008e00ec5af8e191f8a024a009cb63000238845aa84eb07da00045ad8e2116aa011444185d3183e213c71e80130d2100b6005803500022d6c5ac8e2116aa2d8c09f8a15005a33dc80682f1009e0c3a016cb5916c200d40008b5b003a42047918e971d562b3c7068b531a9e3784685868919ea0b7c7a68d0d1b2218cc3a98e1b1ede01643858ac51df2101c7108d7f16aa3de455b8b2501fe32f475e866116be1fbc4268ee3177e082478088af1d1a3d9c7fc802c806b00045ac8e2116aa2d741f6804518262d7a012cbbf1d7a144c7d587270509002e0058b62801f009c01a400b8002002c012800f00822d4a007c00100160094007804196b6282434a8afd0eb605c2007c025001622845af805700b6003c2da84e100160c9c012800116b62bf402480b7140a2744384829d0942000c40f84ff0a1a01046278c590d8a30a404d8f65056a2e2c697811f023a035c6f98dd109f1016e005802500022d6c5aa885d0091015e012800b00022d6c57e8049016e21740238b55008a2d7c015ca0508362bf405b88a10cfe274419781710ce228ec70c8561004e14ba012cb6300162b145b0802b0a0e0c9c7bc80251dc600045ad80591d2e00746c88e0d20c22bf468b8c3719ea0c3402d8b531a1641646a78b5f0af2093c73485d117523be434580090606378c15e82df1c361c2c26e8061189e29b404d877300ae372c65e8d7f062209ac4f68f0100bd018674b800116b60164706801d20c233d41868d91057a386c38584dd1a160d942ee877304d627b465e8f0100bf41dc791875080b72d6c6f3814880af2d6c3a6885d0e0621cc4258fba805700ac5b1403d96b61a5433a875b11661d647fd402b80022d6c00e906119ea36440058025007a00ac02a8d7f12e62bf47b38b5f061a3b8c56283031df23a5c0008b5b00b2383400e8d91057a386c3858eab1ede1b6c5948b61109a3de465e861f177e144c1428a510b523eac7918ebc80ab00048308ac500022d6c00e8e2119ea0c346c886b706663a5c02c8eab10ba28dc82c810f1c1a386c7b78ee315f2378c804865f040634341368b6116be21347b38f791df232f430f8bbf0a260a1452885a91f563c8c75e402b96be002c0048f231b9600f47b3802500562b147bc8b6116be21347b3800116b600748308cf5061a364435b8dcb1c1a33c40e88eab1d2e386c7b78ee3186e002402590591a162d4c6a781a9152a34341368e91177e2be471088ab1bc605ac83a8ebd1f5616a427b82850c263e3467e8e851df23c02015cd7f00022d6c00e8b61186e012c5a98a15158a3de4426906119ea0c346c886b71c1a33c40e88eab1d2e386c7b78ee320b2342c6a781a9152a34341368e91177e00ac6f180519d2e3be466888af197a38fc75e84b51f5607b4169402b800238345ad801d1b221adc1868cf11c362a5474b8eab1a1a11b4188820920ea3af47d585a909ee0a143098f8d19fa3a140158b48809f27ec45c404793f6176201ecb6116be21347b3800b00022d6c00e8b551c42418467a830d1b221adc1998e9700b23aac42e8a371afa32840878e0d1c362be40d986011a1a00947718a9504da177423d8de31ef2372c2208b4916ce187c5df8b6116be21347b38f79158a00b201ccb6116be21347b38f79158a41d430f8bbf0a260a1452885a91f5641dc77c8f00805b41dc7d585a909ee0a143098f8d19fa18a477c8b46804b2d8c012802d14362d7a016c02d001600045ad8b5510ba0122016c025005a286c5af402d804a2d54006802c804b2d8c02384eb007201141f6800b00022d6c8308afd140a02dc02488a11c860a74012800b00022d6c85483c5065e3932012cb531112009436c804b1bea31642b08a3101da00f201ccb6300722d82026c6970d12361201cc04709d6)))) (q (q (ReplayFast.packedGroup 6 0x23f44f5827716c239f42cd800d11fa01745ad400b96be2d745b08001084e000c007886910362d842b585571712109c13b800311fa285400483ed10ce00fc271822d21121abc0058c4e801f23f402e8b5a801b0e8447e8a15084e247441d88d91a0a159c3578667035a0cd4293400b954230b44ab802e8007003c5b18b5f09c20c9c3838011000600045ad80131142052c5ac8ff308423b842b88e6902722d844268de31ef200743878ac51df2016474b8d911c1a418433a8cf51e46416418682eb057a386c385801b00060044005800f16be004c0a58b5916c62284193801f001a2d5200dcee309ba01845368773197a3af45808bbf0a260a1452885a91f563d9a009c5d1166a2d82008c00f16ba2d7c50d8b55000200447108b5900062d8c002800c802300040078b5d16be286c5aa80030ba22d84002cb5b02a20014268400f80062d7c007801116ba2c547b38b5916be003c0088b5d158a3b8c7558ef9000600045ad80591d2e00746c88e0d20c22cd467a8b611ef20154186884d1afe0af44b98e1b0e163dbc26e86db197a187c5df8513050a29442d48fab1e463af2008c04516c61384005800300022d6c1f682f3128e1fbc7dc8909053e2d4c8308159142a00642cd832f004620bc5b089df14a620ec47188d91306314c2b386af0cd601ec14d82990e8e361472a8b59044628d4043843e801f000c0078b15001e2b140008b5b003a36446be85b116aa2be42958ef900b23a5c7068b59057a386c38580111dc61374771800116b600746c88d7d0b622d5457c852b10ba000c74b8e0d20c201246f385dd19ea32840ff82030cbe0fec01c4011801e2d545af800b00062d8c1d983b5074e00045ad885d1bce2d4c1798afd09c200045ad804902b22c245b08b33089e395451a80f7214e2972007c00116aa38840008b5b16aa379c74b800116b60164706801d1b2235f42d88b5515f214ac15e8e1b0e162d7c5ae8ee51ece3be40018d0b06ca1f6c3b983171d2e3aac6868ee516b62d5442e8ef920c217740a88b0907f61a6c2de8f0109a2187c5b08f79109a00445df801b1e460b42002c69b1c85000e00585450026003c5af8a1b16ba2d8c20d800116b60074001800b1c4201144418327038200b409e84a116c22b5c3a381e10a16025c3978245000a215c43087a905ee0584049862110c60bfc03d8bf915622fec4cc4005964e2d4c1198004801f00040018e2116a9000e00780010026000c5af8a1b007a2d7200fc3af1c99003e005854500022d6c005801316a62d8c00185b509d62d6419381c1005a2d843338b5d16be106c38385ef027a128427f850d001e004c5b1832700062d4c2da800b005a199c5ae800116b607045b0885d0091003e04b8161189e30a4049807d00f6002c0008b5b0a8214e4830812d18b240645c285b7049a0902001c00100062d546f38b5a8007002c2a2800b00262d4c0008b5b16c6003c5af841b09c22d5442e83270ba2000c5b0801f00922d7200fc5af0182199a009c0130a8a002a009c02100022d6c00e801f00262d8c35e8b61084e012a010c01300022d6c00f80250cfe0082012c013142a000400f8b6316c23de42138f23004a2d7c4268f671d563a5c0008e0d16b6007400f8e211afe342c5a98d4f1b2218cc67a83891c363dbc02c870b16c6004c09f8ef9158a28545aa800b115e38fc01b86f71d222efc015853902d20eac1d186a880573b8c25c8dcb00a100965ad868913f207845d18a58803f28545af801f004a01140098b6300022d6c096895d0055007e0098001007a00045ad8013158a009400f8ee31d5600c45818cf480632d845af884d1ef23d9c7918e9700022d6c02c8e0d003a364468587e3057a386c3858ef909ba3a445df8f6f16a6353c6f1905905be1b6c5368cbd1a1a3af47d585a909ee0a143098f8d19fa3a1478082091b9611b2012c01300022d6c5aa885d0092004c5628b611ef23aac74b80011c1a2d6c00e8d911afa16c45aa8af90a560af470d8f6f00b21c2c00f8ee3007a342c1b28d0d152a09b47558d0d16be21347b38ee320c217744f690750c3e2efc7918ebd1f5616a427b82850c263e3467e8ef903d9007e0058013075e2d8c5af84e107420e8c506852f07663e9c0008567142a2d6c45c898f10a1004e009800100162d741d18bd316c60fb41d08e2116aa1aa2009c00b16ba3be47918bd307420fb41d18ee516c63a5c0008b5b003a36447068b591bc62d7c7b386a909c2106c5aa8d7d1f42087457c85b10a56372c37882bd191a074422884191d22004c5ad885d08b5004e0008b5b003a1d346c88b611ef221342428bbf0272004c3818d0a802716c457c852b191a38343ed816b0b7a3c0475e8fab0b5213dc142861320c23e3467a8cfd041e19ea005c00100162d647108b550026007c0128b3515262d72016cb63086a28ea012c00116b6002c5ac88831c422d545b18013064e007c012812d00120a8462c8670804b00040058b5900262d747108b5514362d7a00fc01f00162d6401280010026002c5ac8e2116aa286c5af4025962a2d7200fcb6300262d84000800b16b238845aa80090381004e5b18b5f09c2004c0008b5b00162d6400e8e2109b62d54022801f166a009401887590fe23ea4016403196b62d64561888306322b5c4308b590e5e220c018890913c618b436087d30739) (q (ReplayFast.packedGroup 5 0x1a00dc00315663aac0008e0d1a1623bc3c98b930016364415e8e1b1bc6001c5a98d4f1dca010467a905905be29b454a803d1d222efc00d85a91f563af465e84af2026372c0f2402380022d6c00188fd00450106001800116b623f402e402b9ece2d7c5b08f79109a00aa01ecee51df2106201dc8fd0b9d00e61f987c680572efc35f801a801f000c015800e800b000400e8004806f00740ac40098012001a01ac0010396001a019c01d1dc1007e00090608037007c00d851280630b5c21b402f800214da016c00110e500ae68c8002804f0004710402580b2001a00fc01f0509000600080068043372c5ab800b1b221782001c003000d007e528801b801a00245ab4015922236447068b5b00361a3468588890029007600480068017002c003401b820e364457c831c802b25cc3ed8cf50da2342a008cd7f05fa2d52006c00716ad002e000801d16b5001e5a8800720c100260008b5b00122d647108b55001600345af875d0add00360008b5b001200345ac8883108500365b1800116b600245ac8e2116aa002c0068b610a0e109c3ae814c801b00245ac800116b6220c71081e100162c8c5aa874716c2000c7908b5d084e0114334800c80170004004800311fa2d6c005882f0021002e005902f16b1002e50a88fd16b62d64441869b0d3a004400a8ad710c2002c5638abd003627c44f5401ba1022d64441881516de0ee458988d9064a0442008ca1511fa2d644418c5311b220ec530862d0f161e24163400b8d3a1a6c50a88fd21022d6443c8617064a193c40c8b131ab61e3c6b7400996c600045ad800916a623fc3298b5b0d2a3cbc093400980122d747908002801328540008b5b0006002c3ac8009003616d457d869b134627ac4fa80108013000c47e8a1513d60024470891d10750026001800116b6002c1f6801b16c2109c5af886910361a2c3ac88fd0eba00242e789830a8e20f4026834111b216b456f8add087225b2005c00116b6007c005812d0921007e005801b00022d6c2488b61084e285400188fd15ae0fb400c83bb16be155c27182508037002c0008b5b16aa1d3442e8ad6802f32f4009c2db1f6e12ea008cb5f09c6155c20d83ed064e0bcc2d78fa1008610943338136801f2d547868f0f161627144e682af0be62ae413d400d8a0e0c9c217400b80022d6c001800b11fa04b42e7400b8006002c7908b5c801709dc0058b5f16c2141c2138009001e15bc00684c0801f00045ad888900122d7c5b08507084e15ac60c82b516aa2174721884b161e005c151837706e20b846a98937195a05f4013843b01c500361988c4e8017000c790800116b62d74001800b142a) (ReplayFast.packedGroup 4 0x1c247728dcb004a000470680210016364400f8cf5030e33c470d8ef9000a138c34d869d003a2d843fe8697000638c45a9800716b215e400980390051004e0068b5309c62d843fe85790d1600fc7aa805305460a6414d83f907ee079c64b81cf06ba0b82007c00d16ba2d8c5ab87091dca372c01280011c1a00840058d91003e33d40c38cf11c363be400284e30d361a7400e8b610ffa1a5c0018e3116a6001c013802d16b20ad42bc8b0f0a7a3d54151829903b60a6c1fc802a800b3c8c005801f00022d546be874d1bce006c42e8015000a00bc011800f0e7e14c426e8013197a0022005c00b16ad0076268801d16ad00ce5668b5080570fdc0f3401595f20052011cd910bb9006e0008b5b111600b2004cebd001100660008b5b16b22c743374007800e2d74790800280132c040154007800e000400188fd0016006c3ff8d0b1b22007c67a80271afe25cc567830d1c1a00246e5801080130004706800b003e33d40038009000623f4020801b163a00cc5b187ff16a6353c0138d7f1b221adc68583891c362acc755803517263c8c7728f6716be2a5401e8e91004600dc50a8b610056006475e831b0b7a16341fd8dcb212d006e00183131ece3c8c00180010016007c67a830d001223f43ff8b5f00462d847bc884d1df2006a01cc0030072))) (q (ReplayFast.packedGroup 2 0x342c271870916ba1a7434d801d16c21ff40078d7f002a2b3c008873f00122d5c01280011c1a372c010800b1b22007c67a818719e2386c0018b631dca3be40028e3116ba1c24271869b0d3a00745b087fd0d2e2d4c0038579002600e401440099bc2006401882371f4a13742988017001100565ae8b6316ae) (q (ReplayFast.packedGroup 1 0x2d6c5af8b57000a3c84001400596ae000c01d800d00162d5c00f8d9100063c8c5b18ee51b9600940008e0d004233d40c38cf11c363be40028e310066) (ReplayFast.packedGroup 0 0xc0008b568007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408041008848000000480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408041008848000000480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408041008848000000480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 228, 234, 243, 250] 0x408041008848000000480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
