import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e440879)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11462126a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe05b9370)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14968b288)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11f80e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13e8cc)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x16fed829e)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb4d62234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12263d272)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12a824)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a8e4)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x141852)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x109e0c264)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x11318d) (leaf 0x15787e)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668c5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a62d26e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe5dc4250)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14785e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x121892)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13623445883) (leaf 0x17aeee2a4)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbdd742e6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x129e4c276)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf3de0258)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1656c3584)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdbdb024a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14267d4f8)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x134838)) (leaf 0x1de33c6584f)) (.fork (leaf 0x1a224446889) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3544e895)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x116e2626c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14ce92522)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x120810)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x134e6227c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xff5f725e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1518f2)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xb8d6a236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x161ebc296)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd7da8248)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13f6774ec)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10ce12266)) (leaf 0x1a233c6584f)) (.fork (.fork (leaf 0x11518f) (leaf 0x2b9)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e635270)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe7dc838e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1576a7290)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd0d9a244)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13a66d280)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x105e04406)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x181efc2a8)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11e80c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12de54278)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xf7de825a)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14e86c)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12681c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x145e84506)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 47 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 39 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e88d)) (leaf 0x10f195)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11562326a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12789e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14585a)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xc758723e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x133e6027c)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12f8ae)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb6d66234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a8c4)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xeddd4254)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15eeb6294)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd5da4346)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de744e6)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ae0e264)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x18ff1862e)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11c63126e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe6dc638a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1546a128e)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xced96242)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1386694d0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x103e003fe)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x17e6f52a6)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0xbfd782ee)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12be50278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xf5de4258)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1686c929a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdcdb224a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x144e82286)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x110619430)) (leaf 0x1be33c4784f)) (.fork (leaf 0x340580a012223846010) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 8 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 19 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394568a5)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11862926c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe45c124e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1468dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcad8e240)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13666527e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x130830)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1776e75cc)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13b8c6)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf1ddc256)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14c868)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd9dac248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14167b4f4)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x10de14266)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x63e)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(finish h)⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x139842)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe9dcc252)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x15a6ad292)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd259d338)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1328b4)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15687c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12fe5827a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12e82c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x16ced229c)) (leaf 0x2023fc7d8ef)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1448d8)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1aa2744a893) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc4087f)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xda14426845) (leaf 0x114e2226a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xe0dba372)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x149e8c288)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc658523e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13365f27c)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xb5d64234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x12363f272)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xecdd2254)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15e6b5294)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd55a3246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13d673282)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x10a60d264)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x18bf102ae)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 3 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de39c678c7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b62f26e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe65c5388)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x15369f28e)) (leaf 0x1101ef)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xcdd94242)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x137e684ce)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x102dfe3fa)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x19623445883) (leaf 0x1538f6)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13c848)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x165ec4586)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xdc5b124a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x142e7e4fa)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10fe18268)) (leaf 0x19e31c4784f)) (.fork (leaf 0x1a228448889) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c4e89b)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11762744c)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe3dc024e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14d693524)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc9d8c240)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13f84e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xffdf83ee)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x176ee65ca)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb9d6c236)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1626bd296)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd8daa248)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1428d4)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x10d613266)) (leaf 0x1de37c688cf)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x2bd)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f637270)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1298a2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x149862)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xd1d9c244)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13ae6e280)) (leaf 0x1141dd))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x106e06262)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x184f022aa)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13d8ca)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf8dea25a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x16bed029c)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x146685508)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1aa2644a893) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 20 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 53 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f88f)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x13683c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe2dbe24e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14c691520)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc7d8830e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13466127c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfedf625e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb7d68236)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x125643274)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14b866)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x124818)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ee76282)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1338b6)) (leaf 0x1de344678cb)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b5)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 2 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1388c0)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1488e0)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x122814)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1408d0)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x105603262)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x1548f8)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xc0d7a2f2)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12ce52278)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12d8aa)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1696cb29a)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdd5b324a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x145683504)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x110e1a432)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x16625449883) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec568ab)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13783e)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x128820)) (leaf 0x3642e85b0b416628849032)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x15069928c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xcbd9031e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x136e664ca)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x101dfc260)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1528f4)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x128e4a276)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12c828)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x164ec2298)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12589a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c4f6)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x10e615266)) (leaf 0x1be33c6588f)) (.fork (leaf 0x14224446889) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 51 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11a804)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12163b272)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xeadce252)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x123816)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13be70280)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10960b264)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1887092ac)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc4581300)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x130e5a27a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfb5ef25c)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14f8ee)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x148e8a288)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x113e2026a)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16a2744c895) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023f44087d)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x114621440)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe0dba24c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14968b514)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11f88e)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x132e5e27c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xfbdf03de)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xb5563234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122e3e272)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12a8a4)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1418d2)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x109e0c416)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x1578fe)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8c5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11ae2e26e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe65c5250)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1478de)) (leaf 0x3dc3f8780ef1d43385706e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xcd593242)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x137e6827e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x102dfe260)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x15623445883) (leaf 0x153876)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11d80a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a64d276)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf45e1258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x165ec4298)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xdbdb035e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x142e7e284)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1348b8)) (leaf 0x19e32c4784f)) (.fork (leaf 0x16228448889) (leaf 0x1722d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c4f897)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11762726c)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe35bf37c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14d69328a)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x120890)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x134e624c2)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xff5f73ec)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x176ee62a2)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb956b236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x126645274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x161ebc576)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd85a9248)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142854)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ce12422)) (leaf 0x1be344678c7)) (.fork (.fork (leaf 0x11718f) (leaf 0x2bb)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 29 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨⟨(bitC h 6 1 5 (by decide)),(start h 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11ee36270)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x129822)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x157ea8290)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd159b244)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13a66d4d8)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x106605262)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15587a)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11e88c)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13d84a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf85e925a)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14e8ec)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12689c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x146685286)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x111e1c268)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x16a2644a893) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3345688d)) (leaf 0x115195)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x115623444)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe25bd24e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14c69128a)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x133e604be)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfe5f525e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11b806)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee5d53a8)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15eeb656a)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xd65a5348)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e675282)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x2b3)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(start h 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63cc6d8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x138840)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe75c7250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x148860)) (leaf 0x1181ef)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcf597242)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x140850)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x131832)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc05792f0)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12c651278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12d82a)) (leaf 0x1161bf)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x168eca29a)) (leaf 0x3f43f87e0fb1e43a85d07a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdcdb2362)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x145683286)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x110e1a268)) (leaf 0x1de33c4784f)) (.fork (leaf 0x12e25449883) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 47 0 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 52 6 (by decide))⟩,(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3945a8a5)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe45c1380)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcb58f240)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x136e6627e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1308b0)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x19226444809) (leaf 0x152874)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbc5712e0)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x128649276)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf25dd256)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14c8e8)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12581a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x141e7c284)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x10de14426)) (leaf 0x19e32c6384f)) (.fork (leaf 0x1a224447889) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1398c2)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xea5cd252)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x15aeae292)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd2d9e33a)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x108e0a264)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1568fc)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13065927a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xfadee25c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14f86e)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdfdb824c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x148689288)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11361f26a)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2b44e88d)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114e22442)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12781e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x149e8c516)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc6d8623e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13365f4bc)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfcdf225c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1508f0)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb6565234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a844)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xed5d3254)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15e6b5568)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd5da4246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13de74282)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10a60d418)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x18c7112ae)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c6b8c7)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11be3026e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe6dc6250)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x153ea028e)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xce595242)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13866927e)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1035ff3fc)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x17def42a6)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xbf57723a)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13c8c8)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf55e3258)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14d8ea)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdc5b1360)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1438d6)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x110619268)) (leaf 0x1de37c6784f)) (.fork (leaf 0x1a22c448889) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f636c5d89b)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe3dc037e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14685c)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xca58d240)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13f8ce)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1005f93f0)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1776e72a2)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xba56d236)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13b846)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1626bd578)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd95ab248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14167b284)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x10d613424)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x14224447889) (leaf 0x2bf)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11fe38270)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe95cb252)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x1498e2)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xd1d9c336)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13ae6e4da)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x107607262)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1857032aa)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xc357f23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12f65727a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xf95eb25a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x16c6d129c)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdf5b724c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x144858)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13583a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x16a2744a893) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 9 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e895)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1368bc)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xe2dbe37a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14ce9228a)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc8589310)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1346614c0)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfedf63ea)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x151872)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xb8569236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x125643484)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12b826)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1616bb296)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x124898)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f677282)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10c611266)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x2b7)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(start h 3 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11de34270)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe7dc8250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x122894)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x139e6c280)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x105e04262)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1816fb2a8)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc157b2f4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d653278)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf75e725a)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1696cb594)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdd5b3364)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x145e84286)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x16625c49883) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 52 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63cc5d8b3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1378be)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1288a0)) (leaf 0x1161b3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x150e9a28c)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x121812)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13766727e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1025fd260)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x17a6ed2a4)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12964b276)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12c8a8)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1656c3298)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdb5af24a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d284)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e615428)) (leaf 0x1de33c6588f)) (.fork (leaf 0x16224446889) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 57 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb4561234)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x121e3c272)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123896)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be704de)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x10960b414)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x188f0a2ac)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc4d82302)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13165b27a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x104a07) (leaf 0x16f6d729e)) (leaf 0x2023fc70881)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe05b924c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x113e2043e)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f245ec4d379a6e29126c4cd371485361e69b8a409b0b34dc51f4d839a6e28f2686cd0d12d1360668689669aff34344b24d7d9a1a258a6bdcd0d12c1342e685895a9af3342c4ac4d779a16255a6bacd0b12a935ce68589529a13342449f4d719a1224f26b7cd09127535b668489389ad7342449b4d699a5e24ba6b3cd1711ad359668b88d49ac7345c4694d619a2e23426afcd231169347668e88a49abb34744514d1f9a3e225a689cd1f112934a64438d291a2621e26adcd2910e935663c384069aaf1e2c1e74d558f160f326a9c787077d35463c281d69a9f1e140334d4d8f12010a6a5c1d50b0e1e6a6a4c4030a59351e3aa85970de535163c7807b055602e26a1c493092a1ea26a0c79b0b021c143724c219842339269fccef07f6188c1f84d3d817a1e3a69dca5714b234e62cc81e50f2d34de51c8cf3147534d608d879297f31e3c05c8bf9017d34ce3c884ff09fa172410a83bd00621e32698c79109fa201c27d4c69915a22bc687c40500ca1e62684c93319e224d2685c94f12a2346607887929a2b25ac4b68d1182021e4a686c95d19f2257a68dc43d014a1e52696c91f123a23c43ec88f29a4f241c05889089a5f34bc48c8907121234846978d251a2e246469388c711ae23a46978d171a462464693891b11fe240447888f311ca235469688c49a43236c3eb88dc9a4f242448388bd0f9622fa697cd2f1a4e345c46c8d251196348445d8d1d1156346c6868d111a2a34646858d0917ae2f5441d4d099a122122685cd0b10ad346668c88609a2b34544374d119a2221fa686cd0d111d346e68d889c9a4f345c6928d231a3a347c47688ef11b6237446b88c7119222f445f88b7114a225c6938d131a1e21dc43c887310ce31a44324d27910e220444180b31a4d34be68b8d251a46240c48288f111e634ac47488d7119234b645a88ad0f8a22ba695c8f311e2236c3e988dc9a5334a44318ced10c934a668788669a4f11bc3c74d17919a33dc4674d259a46348445c4d239a46349468b8d131a1e2224445888310ee21e4439886718ce2192692cd1f1131348e68e88a69a43348468f8d1b1135348668e88a89a3f224467a88929a3b227c67788a09a37343468b888c9a1b3444686887c9a233454688886c9a2b346468a885e9a33346468d8bd517a620e268dcd09108d346668588549a2f3434689887a9a1b3444686886a9a233454688885c9a2b345468b8bd317a220da68bcd091089345668588529a27343468788689a1b3444686885a9a2334446898bd1179e20d2689cd091085344668588509a1f343442c8d0f1a222f345e588309a23342441f4d0f9a162132686cd0d1a1e2f3c5e688329a1f34244204d0d909e342e3c4884a9a131e1441e4d07801220140054d058012200c0054d03801220040054d0180121ffc0054cff80121fdc0054cfd80121f940054cfb800a1ee40034cf9800a1edc0034cf7800a1ed40034cf5800a1ecc0034cf380021ec40014cf180021ebc0014cef80021eb40014ced80021eac0014ceb8f161e1c3d24ce98f121e143d14ce78f0e1e2c3d04ce58f0a1e243cf4ce380161e0c0044ce180161e040044cdf80161dfc0044cdd8efa002a66dc77b001533663bc800a99af1ddc0054cd58eea002a669c773001533463ad800a999f1cbc0054ccd8e5a002a665c6c5001533262d18006998f16840034cc58b3e001a661c59d000d33062cd8006997f15cc0014cbd8ae2002a65dc56f001532e62708006996f137c0034cb589ba001a659c4db000d32c626c8006995f135c0034cad89aa001a655c4d3000d32a625a8002994f12cc0014ca58962000a651c4af000532862568002993f10940034c9d8846001a64dc421000d326620f8006992f10740034c958836001a649c419000d324620b8006991f10540034c8d8826001a645c3ef000532261f68002990f0fac0014c8587ce001a641c3e5000d32061f1800698ff0f840034c7d87be001a63dc3dd000d31e61ed800698ef0f640034c7587ae001a639c3d5000d31c61d4800298df0e9c0014c6d874a000a635c3a3000531a61d0800298cf0e7c0014c65800e0e740024c63800e0e6c0024c61800e0e640024c5f800e0e5c0024c5d800e0e540024c5b800e0e4c0024c5980060e440004c5780060e3c0004c5580060e340004c5380060e2c0004c5180060e240004c4f80060e1c0004c4d87020022625c37d001131261968008988f0cac0044c45856a0022621c2b3001131060f88004987f07bc0024c3d83da001261dc1eb000930e60f48004986f079c0024c35838a0002619c1c3000130c60e08000985f06fc0004c2d837a0002615c1bb001130a60dc8008984f03dc0024c2581ea0012611c0f30009308606f8000983f03740004c1d81b6000260dc0d9000130660478004982f02340024c1581160012609c089000930460438004981f02140024c0d81060012605c0810009302603f8004980f01540004c0580a60002601c05100013006027800097ff01340024bfd809600125fdc04900092fe6023800497ef00a40004bf5804e00025f9c02500012fc60028023000d2fbe0028021000d2fb6002801f000d2fae002801d000d2fa6002801b000d2f9e0028019000d2f96000801700052f8e000801500052f86000801300052f7e000801100052f76000800f00052f6e000800d0005) (q (ReplayFast.packedGroup 6 0x3392777cd0707093b3676688849a3b34744884def9bde2e82776cdef173d3bae68e891298d331a44584ebb9d762302774c07b03620542773caab04662ab2772caf70cd62be25fccbf919d13b8e10b8c3d04313b8667d8ce89dbf287c6918a1c9dbb27c44e689d49db72aac3018aac9db319fc3d44ed786461c843cb4ed5843e1eec10d4ed383a2097273fce7f07961e3a768c2cf1ad30c6c6954d2782461e4a695c3050fd60bf268bc79b03a20d7416f4d258cce198c3d44d239a4634940da87929a4b159c3c74d2383521e52697c33d0f39359614c866b0f31359e11287969a131e6c15f830d05bd342e67683aa9bab37543c84d0d8c46187c6734d3d8f1e34f43e480c09a530a2c14387a69d973b2c6948d0d1a1635c44a68d091ace35946978d231a4a345c497891d1262236c6958d2711ba236c48f891d115a22bc05584530f19349e45a88c91a4e237446d891f123a22f445f80ad08ce1e3a693c8d7118a235447588ff1a4e24526b2cd6511ca35a469688fa9acf35a46968d6711fe245c69789309a5334544bb4ecb92f2261a68fcd1512e935c66b88d1f1a3a245c7658d671201347e4968d1d1222241c484892b123e1f6c48e4d1d9d9623f447d8d2b1d9f358c4704ecb9ac635944734d639ac63b2c7678d1d1a3e3b346944ecf98d222ca765cebb11853b367668ecb0f1e22041e588829d9b1e5c3c9888300822202765c8811cfe220a764ca2b19fa28b2763ca6519f6299a762ca731cee29d2761cec30f1e2c8c1588b209d872c847028b229d831e44760879b16e21c6c5b94ec196e20c3c5b94def9bde2e747468b9a9bdf1e6c6f78b9d1d2a2e6a6f7cdef0f39357e5dc8d0517753afe5e08d071785359e6b288eb1ace3aec69288c69acb359475f8c691abd3afe75d88c498d322b4634878d00c622ba68ac79112d634543ca84e912d93af64f0817d13c53aee45e807d117d3ae648e891f094e12846754eb7954a2ae455d8aab155a2a7c3f78a949d6b017402b4eb3875e116a611c7930236308c08f4eb199d63abe67b8ce89d5b077c0ff81c69d5318147544eab87fa14b2754c60b19d533263cd8cc919821b8a753c42b075e0eaa752cd1900fa0542751c79b0dca208c3734c938f1e324c64e84789d43192c3cc4e9f848608e46744e9b86f23a6c74ece6900e633a274dc0e91cd53a6657b8af91c3e1a143cc4e97983230540a64e9586a63a4e746879a9d230d0c3ce4e8f89f21e42688cd1109d21e52746c74106ae1e72745c78f08f639cc744c48719d53a060af816102ca33a411a8e810f4d3a1e18583110f4d3a163d381a302be055a741c4610f193a061858237043d39fe01f87929cfb026c04e8ce49cf70b541698ce49cf31e5c11282270f8238143c74e778b6a080c3cb4e758f32194441186529ce71e3c23d8c8f08ed39c632687989cdf0d3c15f83469cdb1b843cd4e6b82c20562734c15102ae3094733c16319d1399625184a50f51398e38387030e021c14675849d093e1ea2730cb590e122d6a72fc6810d0e33aa72ec8170d31396e18287ed05fd39661b983469b2b365417f4e579b2a0bf272ac9e102e2278a729c3f908b5394628585070f51393e284850f0f5139363c987971c160c846f98221023630e4725cc2319d1375e31a8dd69c9316b46734e479c021bf2722cba306f62e926f7cb9b173a37bc3a287989c8719ec33a8cea9c830d7412e4dc18f2637041928e3f8fba048271ec257085e388271dc2230f2d38e64cf89ae9c6f27840b389e29c6b12242458e00994b19543cc4c89991232946734e3385960c6c17e4e31830e1e52717c6f7104a1bea6f3cca71bcd38b625f84b69c570bf43fc83009c53323464a847c9c4f2e146808b869c1b1aa47064e258f2a06946ec4e2384a238862d486989c3f2bdc1478af89c3b2d645ad870f0e2233aa70dc2470685386640f87389c2f2b3c5714e15965633fc5964e09974e3822709c2cb067938463f983449c1f0afc19f4e0d885e16a441586989c171e5c19082229bd737ac5d84e099bd62eba703c7030e021ea2702c6c1055a1e5a701c42f08b938063a9874f0f5137fe3c884f9196613da6fec42907e137ee2628cea9bf31e5c19082249bef0d541a14df586aa0d0a6f9c793064236fa6f8cb5905de2d6a6f7cb9b06be2e726f6c6770f5137ae5d58d03175937a66f4878e9bcb18c46f24de988ee205423c4de7994213da6f2c62f19cd378e09287929bc317f42ff87a89bb7376c3ce4ddf93c205a44f14ddd83121e526d6cdad0f31376e1a883449bb306143ca4dd78c66339a6eac0e509961e6a6e9c2bf058a37466a3879c9b9f0d043ce4dcd8f1a1aa421d845a9b9707e40fa8ce49b931e5c6758db70b1617d26e3c79301de0c6c69a4da783fa369a6e2c0e702b5370e146828919d137063908dbf823e1e4a6dec5f1104a17d26ddc79d10561ce26dcc6d70db2339a6dbc6010bf633aa6dac7550f3936ce22f878c9b630b2c1b8833c9b5f1d9c6d74dab8cca36aa6d7c6a30d361ea26d6cd910ca236ae3348cea9b53118c3c64da783f633926d2c2bf05ae1e6c3a68d9c9b470dcc03c81509b431f8c2964d9f86e60cf26cec5830e0a1b8a6cdc6190c3a339a6ccc33d1b2f09541298ce49b2b0b1436a879a9b2717cc3cb4d918f32193466186509b1f093c1268ce49b1b08ac1188ce89b17) (ReplayFast.packedGroup 6 0x3e7e7cf8fa115b13e7e76f8f9f15913b7e69d8edf156534ee7628d3b15393b167628d851afe360c5274ec59d8a2a1a6c2cf9b1b0a3e7450a4f9b9f323e6c4ff4f999f2e3e644f44f979d9a3e5c4e94ecd9d9a3e544df4ecd9ad63b344d84e85869a0d2c7424d6b9ae635ac4d04d739a2a35cc4c74d159af634544bf4dcb97ba2f6c67680391b9600aa7f0ccef0136016c02b4eb18486182430882391d6137f631883f719de14642088dfc9fbf15b41e94fdd8d860f427edc6c308153f6639487269faf1ca41e04fd58ede1c927e9c76f09a13f463b784aa9bdf1dbc30a4d5f836e0672760c1b700d1358e1bf80449b0336046b14ebb9b02243475d8ec1124935ee6c08d7b1abe243a713ce271bdd3b0e7618dee9f4b389c7d24fcf9d863e927e6cb5716c93f2e5aa8b649f932d5c5b14fc796aa2d8a7e2cb3d16953f0e59e8b489f832c4c6ae4fbf95ea2c1a7decaf3160d3eee57a8b049f732bcc5824fb7959e2b927dacad115c53ece5538abc9f632aa455e4faf95522afa7d6cd6d152134de5048d369f57282c69b4d7193ba27ca6b7c9df13e935e64db89c89d973b2c4d44d63921a35ea6c0cd811ac6238a6c0c8df11f1362e5d98d8a9a3f2ecc5db4fa99f522652765cfa91d96265a6becd7d13013ea67d48d1f1b0235e46b78d7112953ea66be89849f4f35f44c14d8b976a362a6f5cba91bd537be5cc8dee9f4b2e5c6f74eed972a3bb27d1cb931dd9389e5b78e269d872db47134d5b96d6356a689cb691a25357658f8d5c98d32c746344e15963638547618b249c2b38545974fa1958a3e7e5578edf953234ee7628a829adb29546b64d7594a635d26bbca511aed3b1e5268d7e9d8b360c7628ec7149634ec52d4ec79d8e29a2762cec514ed34de50d8d369b1328646c44d87942e361a764ca131b09360e7ce8d831d92284476f8a209d933b245174f9d93f63e6e4f28f99939e3e5e4dd8f95935a3b364ce8d6b931635ce68a897a9af7248c75d4d159d8234546bd8d73128a24846b54d159a2a25ba760c90b1abf237c47a4d6190e6358275fc8711ac1362e6c58ebf1abe2efa75fcebf178d362e6c58ec11abe2ef2760cebf1789389e7138b831d822de2713ce271719356e6ad8b811d822dda6adce271715344e6898b7f1d822dd2689ce27171135766ae8ec31651357670a8b3298d331a47618b2698d338545984d6d9ada31a469d8a6298d33b1c5384d6d9d8a29fa6bacd751ada34ec5304d6d9d8e29ba6bacec514f935de6bb8d751a76297a6bacec714d935de7628a7a9aff35fc6bb8d3b14b935de7638a6a9aff3b1453c4d379a6e35fc76f8a289aff3b2451b4d899b1235fc76f8a269aff3b2451a4d879b0e35fc76f8a249aff3b245194d859b0a35fc76f8a229aff3b245184d7d9afa35fc6b789491aed35f668a89729d773aec6be8d751ada251a75dcd1512e135866b08ebb18d235746898d5b1d993e4e1de80310f193e4616286cf0f353e3e5bd8ed716f93e3658c8b171f1a2c5c1518b189f1b1a9c3cc4e059c0a0ac43c74e8182c63a026ccc79d06de36627c5c79d06e63662610c7690f2a0c04183810918413e26677807500ad3b6667880fb01d6038274ccaf715f23a6476c4f8799e616c42c985749f0b1e641ff867d0ca13e0e67783f507e13e06677805900ad3ab66798eac9eff33bc049807500ad3a9e6768ea69c5b33c47164f7d99de01e402b4e6399de015a735c0e71cd5399638087031cca398a729c78d0866394a6e9c2b91ba53dee69185689ef31e7412b8d9e9b6336c43ce4eb5814233bc03b82491d693dde22785131a7d3dd63c6845d102236a27b9c7951c621f7c0c54f71880233dc2998683084d379e6f387909c5338a43c74f6f99ee02427b6c3450f393dae19e879c9ed313fc3c84f6784ba1e627b2ccf30ae9340668087309ec71b8c3cd4f619a061d727afccfb0b493d762f687969a0b34141c14f5b88b61e327acc4590f193d5e22e878c9eab193c3cc4f539a321e2c2674f5199e6071a7a7c6510f313d3667a83e899ff33fc3634dbd9b7a1e5a7a5c5f70f2d3d262fa87969e8f17bc3cb4f4585be1e6a7a1ccf101c13d0612d87989e7f097c3cc4f3d84c21e6279dc2650f313ce667f82b69e6f098c3cc4f3599f2138a799ccef00ad3cc6676802a9e5f04843c94f2d99f607ca795c2e10f353ca616e879a9e4f34041974f25823a1e4a791ccf1096d3c86372879a9e3f1b9c3cd4f1d89f61e4278dc4f50f213c6627e87909e2f13dc3c84f158dd21e6a789c2270f2d3c4611087969e1f1ce43ce4f0d8dbe1e6a785c0bb0f1d3c2605c878e9e0f0cfc3ce4f0583161e52781c18d0f293c0623e878e9dff33bc1f84efd89021e3a77cc4770f1d3bee23f878e9d9f11e43c74d218a9e1e52775c47b0f1d341e68383849d1b1e6c38c8e8d1cd935be6b78eeb124e24a448f891d1a5a348477589271a5a247448f8929091a1e3c484890d11ee3b3c46d8d1b11b934863c680c70f1e241c48688f71d9e347646d844d11b93bae7758d1d1212241c6908d1d120e3bec7758ef91d9e23e446f8d611d7631a46ae8d131d9a356c43887bd10e53bee68e89071dd61e3447988f71df23b3a690c8f111ee34847674ef991b6026446e4ef7834e063a721caf71c862be277ac1ff04023392779c79301f603ac69a4d4f8f1a343c6a74ef18586))) (q (ReplayFast.packedGroup 6 0x1e72744c4851d11401612281e12009446e3c8830d0f36132438d8f16a2331c6c0fb83009c1f1e741a78e0e9cff010473f8796a22b1e6c1868d16a22f1e7488b82d52229445e3ce83551ed944566c790029d8b36046bd90d1120d422e22284e7079240aa86ac2150fd60872842c7991e821fc47b350b186aa3d9a7c7ccf919d5352e3cc87431a95430e3cc90c31ea943ae8758f8f216143ae3cd8f8f16a63f3487590849f1b3e3c7c690d515762b3455a908a9f4f3e3c8424ec39f1e3b0a7e0cf8d1f81344e7c78d129c2b3e3470a4ebf9d7e3e9a764d0931d91358675f90931ac23b145504d77a12635da7cccebf1ac23e645014d75a12635d27d6d0931f5935f675f8d7c9f533afc7d44d3b9d7e424c6b08d3a9fcb358475f90931fc93b3675f8d611d993e5e75f8d611f2d3b7e6b08ebf21263b7c5634d159ac23afc68a4f9b9d7e35847cd51139ac23afc7cc89fc9ad73afc6b08d6a9ae73afc6b08d729af73afc6b08d7a9b033afc6b08d809af3434c6bc4f9f9d7e424c6b08f9e9f9f3e3c7e74e279f1e389a7d2cf8f1f49356e7c78d5a9f8b43547e24fc3a1aa3f0a634cf8d18d135767c68b151ab9444686a8b38a21f435459d510d886610dc673510b81f203f4672510981de0562883c10702123392882ce3713dd440e29a853119d54406675900f0b1a1be279cd0df1e721e9a87fc72105f943f618d80ed1a6942ce39e90b2a1f730fc67450f98f223da440c8e8e9e4b3c943f08de29d632aac7588aaca1ef0c8408182fca18b1a948624f738f2a064c7b950f58f3a0dcc1a150f3923e123448e50f1a01e1b2471750ef8d92403c78f50ed8f2a03fc0d28f02a1d739845af50e98b0633aa873c791075e157c78b4f058f2a069c04b8f04a1cb358475f89891ad5438e17f87fd060143867f98698a1bf08b411787a6a1bb0f0c1d68d0aa1b71e5c7738ab8a1b326642848790a1af38bc2cb8e070e3e1bca765ce050d7a3c42869cebf12f2434c76550d5966a3e4459b4ebf928237544a14d618f2235847c98ebea1a735f47d450d1923e031c48e50cf8f1e1af43cb50cd8886111c67350cb9e0231d477c50c9901e3d5a863c48909161ea26a5c7991a9643162018e70a187204465250c18f1e33ac1e38e8aa17f00b40198f30a17b0c6c18450bb8f2a03fc0d58dd8a1730c3c3cd50b785461abc3cc4c9386c60d241a34ecf9d9e324a85ac1ab0f1d422e5658ae115de422a859c6c91e1d423e3ca81a5211d42c65a98fcd210a42be5af8b611be22d345a74ecf992a323476750ad933204cc4cd4ebb93123e82696c31506b234126c0cd811a5a3aea855ca89153d42a64cc85051335429e57b829715f142963c884c30a0a3c62851cb43169d3d3e68f8d8a992f0d441a34e5f95ee397c57c4c9f993e325c7a750a189723c8a845cfbf1fe23f045878fc318d2422a649cc931e9d427e2648790a13b247c48e80cf01a633a284dcf2319cd42666888790a12f2bbc580509596022c3a849ca4720a22922848c7950356423e07f8dd8a11b069c6ec4c7d9e2e31f478c508b9f8e2cec8429089968a421e5a88b5e9acb359467450859f9e356c6f58fa31a3e38246c5508389923c6a840c1ad0f4d41fe0d3878ea0fb27044ea507b8a1a3c6a83cc31b20c941de1fb8efe996b39b465a8f14a0eb3bf44098eeaa0e71e3c242840f1e0141c63ce906f86aa3c1a836c7990b0a1d34738506b88223bfa834c78d0d5a0eec833c78d0806157c7ad506581fe0bf2831c0ff06420bf2749c3611d254186774905f1a321bca82fc37901de3ba2811c7990802408a82ecc8318fe3d5a82dc60f0c1a1ea282cc78d090a0ff46d9501d8f36403c80e50578f361e44264871b1e3d41561b98f6aa0a73b5c18050519a96074c3cc504f8d3e1aac703504d9dae0c847ae504b8afa3e1a824c79b1e3e403c63d8c811e35411e0aa87dd02ad41163ce83731a5d410e06b80d50f4d41063ce83731bed40fe39e879d1d2a3a4281ec16101ce403281dc78d1cca403c1da8f74a07301f403d8ef8a06f1e6c3d48e070e2a3c8281ac5630aca381a819ce731dd6320c8075031834a063a817ce330f2540b627384e519cd40ae1d98d0aa0530af415d8ce4a04f058c039815499371e641fd874d204532466488c9b1e0140962728e2ca0471e642c28feea0431e341ff84851b65407e224878d0d4a0ffc24285591b6540763cd8f151e3e16042638cea998b3c7c6628e6ca0371b2c3668ce6a03315e47b2501781fe1e442aa8d111a4140561869008a0171b2c8055013824e04b46e150119db23392807c7050e0e33aa7c1c40d1f05343e687878ca01b05643e6815a9c7f1e4c71f8dbea01715ec7c3500985fe1f841834ef185823bc2803c1a103661e9a802c1cb1ea1400e3ce83551d2140063cc835500ba3d9a6fbcdf70f393ffe3ce83731ed53ff60758f429ff70d3c1a34e6380f201647314d958d923654186879a9ff300bc0818f309fef110477f4ff58da21b4c6734ff38d4e0a8c3cc4ff196022c0c70f8aeb15a62b6a7f7c7990d4239c27f6c30d03ee0c0a7cfcf9f15d93fae56b8aec9fd32b5c5744fe795622b1a7f2cec515353f8e5428a9a9d8f2a145504ec99d923b1a7cac9e713f93e764f38a029d9b3b344e84d83937a27426bfc9bd13ad35ae6b589ae9b0b25f44c94d159a2a26327d0c97d1319) (q (ReplayFast.packedGroup 6 0x48ce6c389eb140148c6555922fa38e2ab2916cc2719d13f368cb8b42a18b43143cc4c159ece305479d4d87a3ee361a764d1f71d9136268fb8d889f5747dc7d54d37a3ee34da69dd1f71a753f968fb8fe49dbf47dc76f4f8f9f1e33a2875cb4d21262d448758fcd16863e9c5a08e6116bd48ae3ca81a51bb1373e6cb8dcea453092c3128798a44f300c0a8522581de0baa706c6bd1c193c3e3ce87430c363c3a844c3211c553ed65448aa51d6e3ebc5668fb515be3ee4577919f16023f1c8d890891f4d3ade5528eb6a4471da43ce4f8184aa01dc7c052219dca2b9a90fc37506e21bd290ec313061a3a8a90dc79521da1f448475219933214344cd52179556184455652159c6e27aa65bcc7d196e3c62909c34d1a09484632186411cd9483e379882d0de9483635085a91cb944c65ac8b5b0e2244c27b4cf6910163c62905c6a1240145268a48798a4130ebc6734d639ac602a2903ccfb19d530960d38157184a0542902c4111df136b68e78d231e0545268a48daca3cf1e6433291e6a407069c0a8518b80de462a6fcc7971b1a37e2900c6b91c4147fe0b2815f0f4d47f668c8158a3f71e5c78987c11acd47e628b851919cd478e3c691e3100e40828fbca0f239e28327d4cfa91312264284dcac31582092c3128798a2632d648988b5a9feb3fd484d4d3f886a34fa8fac79b09921614786cf0d105a39b28f9cc8119d547c6248849719d547be76b82fc9853052c614814ca0df1e746c7906ea3db1e6c7b188211e3d3026220844519cd46361fc8efe982333a4733805f182246346048f6ea11b42343ca51eb95fa2bfc7728ae71fd138c63ca81931cfa38c28f2c791076a47926f6c66f1bd947a612586210f31479e2c190c2a3cb31dc87c51e38f1a0ffc2428e82a1d31e6c39e900f21de44fc26290e8a3c304a40988dc2a3bf1e6479b87c71e7547761ad8d04a3b71e5471887d51e0547663ce83511ed9475e3a48f609adf35bc4e689d89adb39ec7b54fc58f361cfc7364d779eae32547ad50338326063a668ce6d19a23c8281ac78f206a40ca887c79b1c0e1ea43a48f629f833f048874d5d9aba443a7e1cd5d1f85361e6c38d769f533ea44d3510fa21e3f12849d10f168d385670a8afb161935d66ba90931ada2a4a8eacd75151d44466ba8a8c9c2b38548884c69962231a28e9d12108621e3a8e8d121089a1e3a8e7c791033215843c64e4da242112c3c74df39be639328d3cc5d234d43be877879aa23b185c1fd911ca1fb03ec87e50b3a1661e728e6c42d0ac61224775504b8d96412a817cd11205d415e1869056a0ab145482a879ca397144c1fd8ff69ff307f47fc4d9d9b3a1e6a802c1fb059a40128e4c62b2239471e3048e9f0c223e3a898c2f5226145ae8b587949e4b3c943c94d2d853e34b28e2c31f035a3bba8e1c511097a139479151c18a2610341f98ff6a017187c8054e959d2a1ccc7484d599a1e35626a8d0511aa1436686c899a9b0b3afc6c251bf859a0b3c67251bd8f3a39ec78351bb9cf63d428dcc79d0c361d5485951b78eaa36ea6eec6991cba377421f809f0f1946d66d391b3861a0bfa8d8cb0f18d1469e8d3879aa35f00ec79851ad832a06443d351ab87763e4c10b51a98c361e728d3d00f098e3d8a8d2c4c11e45468e382858f0ded468616382c919c9346e05080a319c944868908d1b0f19467e7e08fc2a33b2a04544519ba30646143d34e7f9cfe1e4a604cc09181a053a7efcfdf0e55466657e9197a2222c2c70a519597de2f9c733806f208d464e4cc8e4f133546464cc81351335463e13c8ae6a31b305460c814e9823304460b814ea3172fbc5f381a71cd146263c68db3100e3a0a65bccb719d5461e5f78bed123e247484e80c90f1a43cc3c75095a12a31a28c2caab04822ab28c1caad047a2aaa8c0caab0fde2ab28bfc625048e1e628bec2470f3139262d78e489edb1e7478387f51ed945363c980ff229945ee3c786bd1df145e606384a10f193b16762843f11ba3604484890721e6025c4788d7a9d8b1e34479912111ba3b12620cc4119d145de4ea89eaa1b71e344798ec4a113443c8444eb79d6e436a8bac6bd0f1d43163a190c49bbf43143cc4e559caa377c3d34e6782c2399a8b9c355068d45c6313862b19cd45be3cd873f21dd45860848bdb03fa00bc8b0516d848e0dcc737516b9e061f446ec5169a01e1bea8b3c7971ace1fa471d5165834e05941b4807b02ad458e0518f30a2c3339473e8f30a2bf0ebc685515d8f1a1aa41dd8f56a2b73fcc35490d4a2b3278488189e2a2af086c3f382189da73fcc3528ed30f31455603b8f32a2a7024c04a8ce4a2630bcc674870f226145465808b5f161e2d44634914fa21e2d128a6c3211a69452e3f38f3ca2930ffc6754fed86423fb28a3c451089e339a784cf090f9e3c2a8a2cdd51e19450e1fc857b19cd450614187e90501382e01e8e0aa26f44dc3cd4df38f2e1e4c01a83211c762ffc6f9513f8f361cf43649136a27b15643c8513b8aae100c7ad4d0f80c6343a89cccf519d144de7b188191e2944d6343900f226733d41498ce8a26333d4675512f8b2a3d92896c3210f2d44ae01e878ea2531e4c79787bf1a4d449e0718f44a24b41442bd8f66a24701ec7854e978f323a5c02f8f3ca2430264226878ea23f2a543cb8ab5156e3b6c5408fe2a23b110c8354d9f9b3e) (ReplayFast.packedGroup 6 0x2bc45808feb21d54b2e4e69105242a48465028a011b124842980c91f123a4c0482191ff2595328691c8ca11d454cee38384cd24714ce63c68e65201e0ffc9364f8980ba3e2299bd2390dfa1d647525113a2263b2299ac55b0aa6381a96ad2d516b14cce09d81589ac33584941533193d63e7284acaf121294cbe4e69214994b329473352839b56403c9418cea9b0f33ec7334f999f32361a89dd13b0f194cb61a78d8f1e0d4cae6928660a6530dcc9615327886a10e4673532598de339a951c78f1d124a8c74553239f724c86577919f16024c7e8d89087969a1e6c59f8e61210d4c7671c8d7e9f2b3b3471b8f94a63747e47874f4f969e2d7c5ae8d5b1a263d3a98cc48f1c0d4a0e2c785831ebd4a5e94b92831d314a5655b9294a62f2a24981509d923e033448e52f1923e2474978909c9d9f3b3c3478e72a62b06ac0c75313a31a339a979d2f30f1d4c269848ec89d5f2d645ad8e1d05ea0bcc7574f099e121e3a988c7050b1a1bf2987cc6518be318c880530da1262d426abce7f1aad4c2e555860d15594c267048f94a60f2aac55692171ac14c1638590c698f731ec7ad511fa52a460488f5303953e4bd2980c91f01ae247297fce3713d54bf657b8af905220a543d352fb940a3622620cbff18814be64d19290a5ef01cc0ae52f5956a4a52979c1b11a894bc667c91f09a87350c8074ca5846a47fa908d1111b0e426a836c79b0b0a1a84836874d0a5648446524f2d84563cb2977c0eb1dd14b5696a8b5aa1d746c457e90eaa45f2a8c7d78e1715022b9c544909b153e2bdc57c8f8d0d0e2aac5518faf1c2e2a045738a8921362a7c853922f1f194bb65738eb122664b7655c8fb9251e467c56f8fc715de4b72975ce3913854ba603e9046a1d7465c8754e099c72360a7c7caf715f2429c7c74eed9dda38228d0c37323413f9e7f192311fcd4b9e5458a9e9f1f1a1c7c752e59b064982971caeb25c32ad494a8adaa5bf403c37c52dda2a23e9a96dca011b0d4b666748d8d1e59309603d8c24a5af23c43c6878f120e43cc7664f5183be3d4264bc36306963a428d0d1a1192d3e6e7cd8ec8a10f3f1c8a790871f4d4b5617982f519d14b4e5ac870916b54b4601b80951ff130266048ce70792342a756cead19c93c2603d8f08a59f00bc7985213832e0a9490952cd812e064c77b51278f360d4489352cb8696053a8e5cce70822472a964c74d1cd93f967f28ee71fcd4b1e7f18fe6a58b27840b789e2a58740f474e52c181c63d0a82dcaab20b62ab295fc3b5090e3dd295ec3c720ba3d1a95dc19f03223c0a95cc7510f514ade21d842f211a1e3a659c79b19d6403c6598ea2a56b1af434c4c7b98f636ca959c6a51eb54ac66d583ff1ce94abe68c8dd51e853d3e7138eed1e9d4ab68538ce925572bdc1498af8a553317c860513395ee2be485391331cbd4a9e3cd8c5d18c2131c87752a58f36160c9315149a3ce4522951c8131df94a862bd9246a53f33dc6754c9f9b22327c675529d9fca3f9a71ec6bd1c794a6e31291d30d321af412992999a361e3a94bcaf705222be26c9c7971b2620347a5512da25a1e4a6efc57b1bbd35863048ceaa1cb185c35c86989e9f37ac7048f4e9d5b365c7564fa39f4638227dac6a50c2e391621786bb0d31426e84d8e451f6943ae72290ea9f1b426c7228f8c9a3b26ac68e90e49f4f39147d34fe7a1363f9a8fbc9ab1a3a47dc6b04f999a3a26ac7cc4fb7a1363eda70bd09b1c2d34ee68e89ab1a753f9668e89ab1fc93b3668e89ab1d993e5e68e89ab1f2d345668e8d149f3734744d58f9aa22734744d591129ad734744d58d6a9ae734746b94d819a3a360271cc9ab1c7135e64d58d78a1a726ac86989b713953e7e84d89ab1a3a47dc7cf4deb9c8a37aa704ce451c114a5684d8acaa52726ac4da5291935626ca947d09b15994a363cb86bf07923d72945c5970df94a262168e8908c94a1e32b918ca50b1e3c21686bf20e6430265cccaf19721be276fc9ab2136347469d8fe724de3b7a941ccfd0f4d4a064d58d1d12f235aa93fc1770f4d49f66c18f9d9f3a361a93dc6bd241949e68288f40a4ef39fc69a52758552341a939c0ef201949c62c28ca4a4df2a548c08a96a3c3276c76e4e0b9c161e5a809d01323c234a2936cdb3101236a2882c9cd13b24412924c79d24923daa935cd1920193f3657e8fcca4d3453c5a852678b6216cc6734f2b98c6317c807870f0f360c3479552658a4a4962931c79b0e0a3c52684c79b03a23422930cf951d913e4e7c98790a4bf3bc488382fea4bb1e6c38291369e570d3c0e882bf1e55496e4f0816b13c549664dc8e37138245da92bc31306013d9667391711ec949561b98ee8a4a7038c76c52518b5239dc8318796a24334743c7890721e635ca86dce6702b535ee68e8d7b21b5347646d88dd1a3a44843c752159386275490a4e1b86e6386a901c07b2405493e8888aa2a49b27e42a489f6a4970dcc1238df6a4931fec74852478a22144c6735245857e4762921cd8d02ea437a7aac7991d4220a47aa4d7b9af636048798908994b1e643508ca4a48333bc673523f8d261a5c77c523d8f2e076c1548f12a28703fc81850c38f32430c8a18e74a477473c29e91da9d2f1e64123835500be3a5c14687e71e7d48e637c88270df548de80784c51d453e3e14986811f1d48d65558e9f1559)))) (q (q (ReplayFast.packedGroup 6 0x3be2659d10525f644444e682bf0f360b2c7308b3f169a3e4484d92cb25b638e492c899b243213246d28cb2a0070dcc73d900300f205848235397952e4dec7d9936d1c2e4e5c82882111c92040c1805397950244449cb8a9715a62cfc3cd911115462ae49498fbb233e421c8d88b0115de2bc45738adb26062a2496d92590e9a149c8d38f550cb24d429cbcaa315724a4c7dd919f210e46c45808af115b64c0c54492db272e4962980cb3f239e15642aa88f31372496496d8a891d6e4a4c7dd919f210e46c45808af115b64bd476392611b06347448e80ab2601340e6818e4ea4cb2cfc3cd831306164bf484d92db24b24994964538f992e437a9b6d2ab1f1e399c97490caa70b07dc3b49384a63309d41388f10a71307dc9c49319185e0b549b6938ea05740ac73f9166a71f185c82887690c4a3e4415f82cb268a3afc7d490d313ee1e6c7308b3f169a2b9c5848b910642273471b8373249643d46b8938f207a40fc5698c3d226e1c1c8998b6712f23aec4e3910525f63eac835879b1d1a422c6d7506b9502444484d92db24b2132409f8e6d208e446403c81031cf536be25f8d0ca4233aec4e2910524b2484298cd3890c4a1da4822538983ee4e2261bc7670ec21e6c224900b0f3640b467384bf1e421c148078d43196e0f1c29c8eeaa7134e249a28ebf1f52434c19089791d76271c6b792131dce2d9c3b38761272630bc16a936d13ee0afc3cd82cb1cc22cfc5a68f91161211243b48b9120a244141b9924b25f640f461b8ad31f5630f435e920d1502444498c86bd241a2a0416582bf0f36402c56989cd16ce1d9c3b08e61167e2d347c88b0908920c8429c85430ac615046d78ced02064b4488c8d351a3240946738f8320d61af434685db0bc2178c98786f9196e381c80786db092a39c46438efaa0d71a6434d8e07226e1d3431f864724b22be483592db15ce426a98cd00302064b441808907041a081418593190d7a176c2f085e3247e39cc7758ea51a861be298cc6990d361a94479931902ca057c8ff9399054e2b9c9bf8229265209ac0688f38a73305940af904325fa34749655319a01a411c68c807d20723c0486585eb0bca1be498c900e9fef3fdc2f18e5ca72f1d342649017223239b27fbcf830f363fdc8658647201e44da6a1c7010e06350a801d24b15a63ec470b83731c6e273415f879b0596398459f8b4d05aa3e445c88e7b1b2e3e0403c90f51d2a241c823913724ba04fc38389b924b244cc96d8a8920063adc5739293250a3eec479919f210e46c45808af115b64bd476392611b064e568f88d1c9b5f0dcc15f879b05aa3e4473d8d9719de368c74a8d19226e4094380870324ce36bc34c4e49857e1e6c16a8f911cf6365c67790f51c9212fc746539386d649d29c8ce7f007a3be261bc32106e649d416a803500764ca473d8d97187e30dc6d18079192e046482382850602057c1538e86987b4dec8b38c3d26514e3e1b982d5006a00ec9948e7b1b2e30fc03c9140a71307dc9c4538d9eda3e2c0758ed9027a40329c5c20522cd4e263b4832105fa43dc07d8f8a9acf34e42cb8d66a2130dc48845387a08a09549be4e498d42392434c4e79986e30f473c5177938245dc96d52138622484a9c2d045185a09549be4ebb9b0a3aec9485383897e39b26e7c35124a60dcc6e7536d81fe4db29c0cdb9225d4dd604b9374a6ff30dc61e8228a14313348504f098f1e0aac784537d864243dc9bb82fc9d3b3a749bdc0350462459a9bcc78d0876156480f92bf201d4dde07d8ce4a6eb03fc0d59032a6e7399c82353718e9a13048d284030aae34646d08158a6df27ac6c4533fa2224cfa7abc78d076e121c7ab536d9cfa40ca7c6c79b1cc22cfc5a68f8d210e2b9c8d88ee516014dae55c928ea6d33b6c54053678b0a172a94bcaf9052a4a5a9b2cc5b1cbd4d8e1a88f06a6071e5c54b8ee726054d8656d919b25e94d7e20188f2a2a33f1c56d8fa715e245429aec6a5256e43929adc6a525693af675e9260a6b32e447838351210d3e664e68f9898d32bf46345357848e41c29aad1d515454d4e57f8c68a6a3432c6d551559b2e4552756ce7b1d594d3e70387a90e263c8299cc78d266a4ce29a6c355048e3962991d33d251e4c8a98fd19f263d4ad621792b4a6973a4c39e8f6ca2eb474468d91750d314d261b992eea28f11442279147203615ec8974d8b89763c8a945c755251537ae6f58d8aa68f131c29653459b0235ec48388f126873e049688e7aa62b346c98a4df5848e37d28f8c91f23e224729a0cd811f414cfe5518fb795724a4a98bd31715b5400e5ed8b912136365c8018ad2a087247c821891c9aeb1ae490652ff937227046bf92fea2c32bc45804f9793723e5c71b9260994b47fc11d8ca4a487490c0b990dea4ff2fbc0378e689d7b27844f18ebd24fd2f765ef8bdd22c13eae7d58d749a6f34dc6ba4fad9f563eb268fcd371f5937ae6f58d1ea51f4a3c7db533da51e2b82949d28f15bd3ea67d492929b13281c6c45291934a4a42996d32d0f394c6e98d879c9c7b1aa471e4d6d9ada1e7264bcc970f394afe95f878ca56f474495b524ba4961e72895c6b90f2e381435d912b1c75469e63091a69d93473c0cd526da4da1e327c0c0931f01422e2d5908aa1fb43f43c951cda39a1e3a6a6ce7f1a99355673f8d549f2b3e5476450eb95b6) (q (ReplayFast.packedGroup 6 0x241c6c08ebf1f5225e475d89c7220a27348698d7125f63eac77391111f62385c3c7879b1cc22cfc5a68b6717221d9c3b08b091cbe4cfc3c786bb15a63b9c48387690f3a0afc3cd82cb16ce2e4440b87670ec22c246d58cc70d1a39d49af92db15122a947c685d10bc64a0c2078c951df5331e6d5878f0d763b9448382bf167e1e6c1658f91161239747da869b11e64e5496d8a891d6e2a949498f8d1f76165c8cf908723622c045788adb25ea3b1c9308cc70f36247c48e91f10932160c93187051ebe181c9904cc79a3a360c4dc84c90e9a3a8c6a78cc71c0d4cfe573909b1f724b6c8cf9259272a4cfc264874d11e62a5c7518d4f0d4a3e1435e92b51c0e178c8e6537380f24dca5fed02d17f949c67c882bf059639248f88979167e4e5496d8a891d6e4a4c7dd919f210e46c45808af115b64bd4763926113123b32724c79b098a1c1c751535f9b023aec92c935f27294c863a387a8a72b360475d82bf0f36496490a84c91b4a4e52836cc97120e360475f8fa912f23aec4e391051c6e27348698d710ed21e749c382d305aa38a44fb92fb1f56492c5698ee70f1e0afc3cd82cb1f222d9c5c8881716121c6483689b924b24b6c8ea8fb11c2e49ec54b8aa315723e349498a8b24c2360c99092191c7226247d053218f3a0b2c7c882bf0f361c642c29397167e2e445848e5f26421e747c882bf0f361c642c2939724960dcc19086bb241636ac724927100764c6474a53219f762b9c9904c97920e360475f8fa9064225e475d89c7220a38dc4e690d31ae21da43ce938705a60b5471489f725f63eac909924b15a60dcc3c782cb169a0afc7c88b671722205c3b3876116124504312869521ea325c74a902b15024a941898ed5045e08b4118822b1b5d4a96311861f205a185c57389f712f21e6c7308b3f254a437468684bf1d4631f438085511d324842952d2a51b023afc7d489791d76271c88289f725f64444311861f205a185c57389cd0f36398459f8d4f18c247c472f92cb2422426c68e92db11e6496426490e7248e34346908d2326e136be8039328a057188c30f902d10521e6c2c28719205636bc7464e2981fe39f40d29032a46f48dc9415081833e4202815d02b076608cc9b34ecb8c46187c8168d0d10521e6c3c6855919020ebc765863b1eb54e1e3b4879d208a094c0fb93869d43076c789502ba11640aa779c1b11de544d62849128a70742a49764d019b0e4032764c313060d30a631b8639226d47d63a691f4a42327346be8fa90ab2155447989b91af648426a7c79b201e3c7c9528dfa998f158c207848f1e0138ee3b4879ca3eb1e6c38c91f4a4eb0ddc93a4ec186f2078c9125141a2821da43ce4d5f825633a27c6cab925262a5c59f9303153e2b6c5788fbf233e3e326a8c817202d4dfe6888e2aa397366c8e55141a2820d4415f87691ed94dde0819376a713346469a4c2d82f605e4674514183ee4504616825906424e243c7803d05564dfc6a881d91abe3b043fa82550f36414471d878d0ab21a9421d8cc71f220ccc73d810322321d843b383012716083c18891371e4246548b1874d1baa353c6148ec90295331e8a08255185a4df271dc255185a4d0c9be4e8581fe27da793c0e702b92ff625f8f16a48725e475d4f098f1e00f40d88f089e172d9c6ad4ebda30a3af28a0c1f722823e443cd93890f1e00f43b4905106420aac9bf90f506e606c403d8c97208e3a4c1a6939326523c2c0af91372486032c5fe8e870e123c9c7424ecb8d4a1e6c68683af1aee3d6c807863d226d32061da8f75190243e29c5d03b1cca0ffc8c451418ed241129c2c3651d0d4e263b49389057e47629c4d3890f3607dc9c282590c4a30b419082550fea45047c88e7b020600ec88c938b1c0a1af47658e3b04e6411c0b081631b194e2e3c6842d0ab24afc80f9051272e33ac3cd93791d4612fc89b874b0e8e1a9434c876706024e2c72983f909e236cc73a90c7198e0814680871d22cd4e2e933938aa28307dc9be53978f3613143838f20a70b1e6c9c4876920a24de482283731f2240fc89b5389a7124e1469181b10fba0dcc81386910ed2492c3128449272e185c1b988290c4a41447c882bf0f3640fc89b91410f360c8467681031a1a44649c151419cf601e4823914102c230fc89a8ce91d4233d4714900ea72f1da4822533f9d7e3ea45b3908712f246c475d8b01138e441457792fb267d4d161b587a6a70b4e149a28ebf1f52434c90982bf167e1e6c1658f9103ee3b9c9c48d23161211243b48b9120a20c844e68e37036206940d987dd03420dcc9258d7113ee2b4c9cb837303ee0c8435e8e7926f6399c82380791cf600ec765916704e64e3a9cbcb6712f23aec4e3910525f63eac9cb93451d7e3ea419081f71722492c56989791d76271c88289cd21a638dc6b889f725f63eac5b3890724260afc3cd82cb1f223b9c58484492016483454091111f62385c8018ced020600ec7fc911906020c2c97e930103ee0c0418592fd0f3644647738fb11c2e4834540900b12f23aec5b387670ec2241c7308b3f169a2c2492389b924b2499496d8ae715123adc9498fbb233e421c8d88b0115e22b6c97a8ec724c2360c7c185e31cba3ed44c48f2f0d3623cc7d08d1d1c72410c681899a9f0711248bd8e73191630da980d3011a4226248168fa11f0632cc57384111fee) (ReplayFast.packedGroup 6 0x310467d81cf187208d467590031abe073c4cc899b265e310496890dd1cf24d0a86ec79d0ed24372801c78d11e23ae494090031d3e043c0868e8101fe1e543c8878d087615647c882f9201a3ba403d816506ee1e9c14f835b235634146bb81370d4a3d02740d009040e082c188900d1dd20ddc7404e9f938e434c6b789990f22266c9978c411d3e363454a8d5f19f6073c61c82352006270c4ed8edd243242a46758aad15ee0c046958e2b040e082c3cd8a811f5a3ecc93889f925f644445518ab9251e38046958c351c562cfc3cd8f9106022e3c3c8824916124c043ce91e90f2a1e3486c899b07fe1a94859923b2122474c8c48f5b093e1d8c3af84f11c0e4872859c795216642ec1bd8ff8a6032b549498fbb233e34ac61a879516ce42440518d1b270a307c84391b116022bbc57382771dd138067c8879d0f1a1e4490c90a91abe33ec67589991336143c86c8e010f2a3e443c68791243242a46af8cfb19d6266c86c923b2122474c8ef83ff0d4a35dc6d984f1093e48743b1875f1c0d38068ef83ff0d4a1cf46dd90bb0ebe474c8c4849f1c013fe69778d1aa70b3b441668ce4a00726644cd812f2006040c01b83010412458c3ca824706aa1da49c28e90a00739e44cc8d8f23760d5402e8267040e0c040869254a70b0db49c2538f8f2a346c8484e7981f60b546954e8d861a0afc80450dd8f2a06ac86e51bba3763392908c05b1efd43763ca80ff012e37627a0c79d1e6e3d048f48e9302a20dec70c4daf89921cfc78f52a59cee07dc95a87969f0b2d7c5a8914f23624c8670f8b009ebf2f945ef8d9706e609fa85cc71b2171498e18982fe992b3a4c39f8f06998f03e40718ffca6db0a84892535f8ce219e43d4512f8af244ba725d2f925b539a657f9196981f39ac61f4f2782c23c9a61fd14b1ece30fc6748be7181e39a25ffcbff1c9532960b08163194a08dc11f8ce89f8b13247e24f879b72339c6eb8f869827304c9af50c58f3218848624ef38f260c8401e8ef2986f442c8d7514b8f32452c79f535f8f3230648a5935e97fb1e3420186a51b654d7e60c8c131e7d4cbe0958792a5f335ec75f899125f24cba938c7690f394c8e59f9322a72b1e3c8078d43078e3baa94bd29715ed4cfe18b8300a32b399c8ca5113939a444a64bc6bf081e19829b9c78d0d5a394a76ac2b906360c1264dc7990c46326a80cc59320313cce5ed8d8f00ba3cca6afc99913361e4c8568d5e9c530ce40ab506d81ce3ba26b0c7970b2e1afc7ae53198286476a782c79503263c1269dc9b9139a38dc69d52e59372273471b92e49d3b441c96651f5a3ea1e6a7acc78d0d5a0eec7ac4ea1a07a3a8474e4d758c2e35d27c6d0a51b7d4e2669193889b3b02547984e858f36160c92e502b995a483a80fce8923114de61b381589d4308ac75052cb9c2e3ee28f6c6211ef130a63cd84bf0d9a39b29becbe117ca4df29a1c35500c20a846c78266a6fb0b549be4ecb81ce33a28cac06b208d4e1e0fb9386a28342a490c8ceaa70f27343b4879d270e0b2c15f879b1cc22cfc5a68f9116ce2e4440b87670ec22c241908e37228200f40d8837324964954155903d232a2b4c68c8ecb22821da43ce9343270d3b2e3c688f10ab21a946bd938b1d7e3ea48698d711b1a25e48b382291d7634e40ed89c70df24ca42f085e7215a439472e898915ce18947658c291f423a5425f902515f238e48f6924d1502347c96551418ed21e7471b89cd270e0afc3cd82cb05aa0b4c7c88b671722205c58483210f1e241c6c08ebf1f52434c6b88ee712f23aec4e3910506e6492c56991410f1a23c49bc901f0ab21a948798d1d257e48546c48fab20563a1438c911910322a0408180ff26ee44446cb89f719de3ec474a92db1c2e36745448ceb154a3e3495a85db0bc2499c26686f89d0b40ac4838d811d7e3ea419089791d76271c8828e37139a434c6b8878f22821e3487988f11a3a48546c48fab102e156495f901f0ed21e749c382cb057e1e6c9bc924b15a60dcc7308b3f169a0b541698f9116ce2e445848e491d46353c72f84c91d2a26e412a8d971b064ddc01d8f9d06023a1413a8271263235841144e85a3aa2b9c84d8a8124f6082c8b3502b920e360475f8fa9064225e475d89c7220a38dc4e690d31ae21e3c8a0878d21e623c468e92151b123eac40b8559257e407c3b4879d270e0b2c15f879b26f2492c56983731cc22cfc5a68f9116ce2e4458486250c2e1a5461490f51d2a2b9c57c902b1a9e2a0488c8e85259545063b4879d06e64e1c15f879b05a64504190906d1c520c4c88c8ed526ee08c411593729c531da43ce924b15a6241c6c08ebf1f5225e475d89c7220a38dc4e690d31ae24e1c16982d51c5227dc97d8fab1dce41b454091111f62385c64b878f05960afc3cd8e61167e2d347c88b671722205c5848e49267e316c62f8cf524324e5490c8c5f1f220afc1658e4912f21e6c5848ee524e223cc2ac86a5076a3ed4944935f07f24b6c5448aa51f1a402c5fe9266a72b2b9c9ca88f30ab21a941da928926be0fe496d8a8921362a9457c8f8d0c821af495a85b3186d4e567c882bf059639244838d811d7e3ea44bc8ebb138e441471b89cd21a635c497d8fab22223ec470b83730f1e4e5493892db25562a249948aa51a463e3435e936ca67f4e1c7c887690f3a0afc1658e4915a6))) (q (q (ReplayFast.packedGroup 6 0x1e3c3c690f32502270c4ed8edd25f644443528ad521a635bc68f8b3f0f3618a43aa8c9d18d62c247f98c5118ba33d490b9219190a320c7d88e4b1c2e2a244e68eb71d0238dc7ca92931b523c6c7638d0f0a564bd44dc8d5915b63b7c2048fdb15e23f4c28f8fbf1ea614748cf91f31baa1e4c5b387551d261b6c0a68e2f02c203bc8759384a3e7303c6dd4fefa01e36bc66087330e762e3c8c992e49b6f486c3c688f10d4a1a7c8798d3b201e350c70385071e9934ee56a879b1b5e34ec399873b171e464c9724d3b9b5e2b5489b8f1f20a213ac4cd92e5171e39ec19d9000a5cb2a046c08ebf1f52434c75d89c71ade347c94089c313b63b7497d911125fe4b6c5448aa51f5e385c75b929313722cfc5b389cd25ca38dc7638d3b1dbe4a5456e8feb15e22c0c7df91b11f86421c6fdc0ef270a0b9c9134cc18f36403c89b90ef198237ea607c33b066a0ce46074ed58f2a06948b5535f8f261da43ca8ced01fe4d7c3f581fb1daa4d7c3b487951b6e3fbc8f987690f2a03fc9af87eb1fde0c146db81fb219a06ac04b8d1b0f1a307c93b8790a3e706940fb87690f2a03fc3f5830519da47cc60f8d3517c2307c8b58bfb25f2358c6a651f38ed21e542d9878f079207ec73e878d1d4e1e4276ac79b1daa47cc0d58e8f1a563b5c6a38d1920224b0468d50118ed237628f9c5b30f1e0f2490d878d1d4e1e42747c7951de202846ec50eb97f6489c6b2833905ce2e3c87552778b660ebc93b8d0a9fdf36dc9af81f70ed21e543af87630b66165c35c8ed7209a0c6c9468f4b1cfe319c9458d470f1e332c3818e071a3206ac04b8f250f1a1e442ae8e4f21f136de3b4908ea6bf1da486685b326be1ae42d987691b6e1e6c3ca80ff0ebe1d8c8668ced1cfe319c1e283c90f1e06ac7f780970f1a1a7c7478795012e1e3434f80a1035603fc3aa938523e60c4c17b87911b7e34d468c90d70aba40428f9c795014203fc9c280970f1a165c35c87550c52414c945900f1cca476c8e793511b513a3e83c90ff24c61e449458d470e06413c68c855d1d1e3c929afcd0b0f220ebc9af878c9d1f393c74750118a123a3a7f7c769217536de3ca80ff0b2e33b41868e2b2012413477883c90f1e028485d4fc59f8a1e6a866cc5118a643343c784390f1a114478251458c5245143c687691e0a36da8a2c6a9087248029a8cc99191a19826dbc7690f1e38343c6921b0f2549b68cb8dcd9c3e2bf29afd21b0f25327664e878e9caf346407f90651cae0ba46a34c9d992e103c64e8efa9a4b34949af914aa66b1ab41dd871926cd33466d38e8c9eab1e7415f91d8a673170499c87690f3a0afc8ec53398bfa18043c687670b5210ec356879b0b0a1d8499c8f5519a24cd478a87471bc237341d8926d1b6e12ec6558d0d1cba49ec2ea85d30f1e1be482f87929b9b1e6c2c285fd0f1a1d9c21d86010ec24ce47aa8f151d264cd42d48cd10ed21e743568dcd1aee18f46db8f6d1cba32ac1659350a4db1e341ff849d24d94d462ea9350a6e71e343c883bb26e53d563cd85fd0f1a1d9c21d86010ec24ce47aa87690f3a18943cd824704a609547c88585269645147f783f9203633b480887929eab3e443b49044a66b154c2ad85fd0f36161499a8f551bc14dce2d4878d08761e442ac9373205a1e343568d771bfe3a3c6db91f30afe172a670c791205a3c5a668c58519a239b4751874b267233843b3934ea3e73dd46bb91f2a1ef080487b53518ba61be27aac7471e29469e9c387909fef3e4c6d4534586c64d12969c35d25a532ce1dd855908c9340e7d489791af9410e3cc878d05421ac297cc78d23a6029a6a9c78d0062354a750cea10f2d4dc62889370a69f4d3c3cd5359a6b21e72765cecb0f25320664087909b9f373c3ce51478c2e451a6b5cd6b25f130de5ef8c369c9735ac725538198ae4e02740c5591d013cf679e87989b5f36bc3cd50198d964062897c6cb225d3b061938ec0a6f74dec3cb4df59bea1e72797cdf50f393e0e76b87229c231e747088f6a9c3338643ce5211849e4842929c2c324a535966b28af6a4cb017c8a54ff997d62f9c6af4bed97e22fb46af4f5b9a460542848c799039e0a248ef523b8c6a41da859d1c119cd4abe78f92af0df5497e186925ea6874d0c3cc53018e8e1d2c3d44e0197ea39ea9c5d38b0f1948b66938bfb245949c673b92629c831e640e88e409e830b048da4ee99cee0c348044e81a39e43b2992cc631d3d329e65393249acb2be48538d649d3f1e3c7448ceb081e3bea9a1c1cb1ecd426e01a8dbea5a7017c0a64c41a0a23052801c12f1a61312667481331a613b2e71f8d27006a3b2a5fdcd2717f634d279ec05f051a3cf2997cd191a6942b64848d810f2225e475d8999133642b48549219265e26246248cf719d6400c1808d2b1c5642e4102820704162a04620828d1b023afc7d490d3138e35bc7c8879d21ba44147d6805f171e1e6c9698b3f230e429c67b8b6721361da43ce509b8f2a27e485d809701464bec0508b0911e244449c29281169a4bfc87492db15aa3cdc84d8c3515ce346c13b92eea1bb1e6c264873f198931061808207040a370c1238c40a0072424624807113322424624810f021a2fbc85690da98734e1c805879698830d5402f826698931e444c48999133604bc9978c49243242a48568d811d7e3ea44bc8ebb1abe) (ReplayFast.packedGroup 6 0xb541698e7d0aae393468d878f20b21aec8ec879b030232fc2cb914d0f2d32fe65f900f229a4af265fc2d505a6346c3c786bb05963e448ec8183030239340bf86fd06f61d5c3a89337244e39ec676917119ce37742a28761197e3c04244848b206e1e42801c7070e0a151495150378f36132481b52bda57a1e5a623c79b0f26130468c8f911dae1bb4180932f1a4e0c4c6238bf520063c7c7908e7b1d26414460092271e7e3d9c1b68365188631343d352238f261e3c91187930f1e453473f93911dd64a8c6a1858f266d488e3cb8597272a4a1437e933719f60dec3a88f011bd205440ac90c71cfe30347928c270f221c546244ecd9d9a38dc7ce5075a0ea1e3a87dd0fb05961da43ce50fb97ee43ec0508e7b244543ee3c78bf71f22488c73d8e771c9a06040c191d905f6301c0fb87970b2e300460186bb0f3615143b0876720e64e5487d8d191a6a39fc8e68eeb1ac236dc913815b0de2431c19885371a4a475a87dd073272a1e3c71792390ea21c74863865f1e01304e6008c03180e349c5fd922702b60cc46138c13229643ec7b3532fa65e46926e2c1611b8930461158231182130ce6198bf719c9456e7fb915aa3b3476415f87690f3944d63cc8dc3229547663b491d89c733b5c1824cfd8b7e16f478b50bd861a42f2765d0131d954c86186832106113ade1fb91c8a6a30eec78b4edda0a2074478a50ad8b2e1d5c38f86fca50326243c688f121e64a029c2cc4f18a2499c35c8f5ca133426417e4e739ce63bac6418cea9caf13246704e8f81d649528acd2c524c142260fb9088a58b4b148ac4f4d903a3c6a6dbcf5d199a3d227a8c1cd1ea1384e1b78e129eb31e3c22486bd1ce541a63c690690abe100c40a8f58a4b7348c8065159a2b233d492d8ce898d73bd48314c1b806e1e4a60bcef505f930de04e802f186d378e3c98d270f86378a605cc0b182e054a94fd0a9253e357a6b2cce70b223d92721ce4319ea3592960d1370f214d7e1898ed706093bbe1578eeea51b0c5c18f87a69fdb18046de5145875a0f1468550cd8c521ae42d990cd0d321e4c3b491451f221b243cd879501fe3fb42cb8d2b1dae16cc946878f061a40240fd935f1dae16cc94687950f1e03fc3cd830d25821e540d58c1b22d61e343528d170f314d7e68d90baa28b2c243b489f90f2a2d9c3af87631fe643348a28a810b66165c35c8ced26be31ac637810b1b6e3d346658e8f0b6643343b1875f0ed24d7c6358c6f0f2a042c6db8f4d0d7207dc2eb85970f2641340d5803d1cae34d2747ca951eba3b5c6958793131206ac6818e8f21a642ec76280970142490c3c688f11cf64e144e386a5171e35bc3cc8ad51a3e42b46d38c1f1a6a2fec05780b3016a247448492811386276c76e92fb22222a8c7d78e1726a24b6c5448eb7153e4a4c9908adb0ed21e540d592f5155608e486d50ad93f2262468190d32486271c6b78d1f15aa1e645c787950eaa3b5c69587932176025c47881ab16ce165c829831306221e444bc8fa1215a1e444fc8d0321a6271c6b78d1f15aa1e645c78795012e23c43c6879b0f2606ac38287070e06381c7328eb9232633f42ae8e391b52270c68789db1dba4bec8888aa31f5e385c89a8c1f1a3630d461793431e6e312c8ed8e4b23360abc1368d069c972ae4949932115b64bd454f8a8925b6051c97f513592f21e4459f879b131234d489a80b51e3624242648e4b1f2e2a247638fe31d6e4a549498adb1f7d42b66d786f71a32441469a92fb015e02d4888891d12122a8c9408faf25fe385c96d8a891d6e2a7c949932115b64bd494a8aab1fc642b47cb5351939a485298fcbed1d614c8659f8fbf95e23efc990931e9e9b1e542cb86b90eaa18a42fc8dbd1dae07dc69587931c5606ac01e87910f3634d46df90bb1a320ba404b91a31c5e1e3438387031cca413c34f8e4f0aba3d346d4935119d536de3c88db7120e360431487550d72165c866935f18de32743c787690f2a042c6358b09228a2a042d98ced0f262624921904d034a0c1418081f7152a3d247208cc109da266c4bc8dfa99831da43ca81a5120e1e3c3cd8ccb0ed21e540858b0913f21d7c3b18ff321da486c84791cf0f1a23c435290f315aa33044bc8d3b0e06403c6a1919319ea36a49728d0f181e2e3a6fdc9f91b023afc7d490d3138e35bc68f8fa11c72270c4ed8edd25f644445518faf167e2d9c7f989cd2436423c90a878d11e24b6c35290f315121e6456a8f951d6e2a7c70b8fe325264a5456d8af11f7e467c99091b11bf61e643cd9087171e39ec19d833506723004601815102ae3d9c8a58d1901ce30640e7913921e139063b48ff31de2486c847878d180e30043528e409f0b2b6c5788fbf233e3f1c7c28fa69983473c3cd873f0992330464284f49b6f45143f587690f2a4d7c3c8879318de16cc2cb86b9209a419486681a5131225e4186879b062618a43aa8c9d120e1e3c0858c6b161227e43af87631fe633b46ec8db70d7243343b4879526be31bc8a287910f2606940858dd90fd616cc2cb904d20ca26244bc830d0f360c4c3148755193a241c3c78b0913f21d7c3b18ced19963b543c688f10d4a43cc56a8fef228a2a043b489f9120e360475f8fa912f23aec4e3935f189e1e444c48ced219a31bc3ca810b061a0c4c3f587930b66165c35c904d20ca06946ec8ed511e2)) (q (ReplayFast.packedGroup 6 0x1e3c35d861720e633ac3cc934b23cd41c630b90710f3144f6075827902a141c6314862d20e13d2e3549200a6a34d443c84c7998f23d2a9afc6c9262132ae72d87eb20c5446e65f81831a56446c3cb8cbf0fda418c3c9511b997e47643cd8183223634ac76b8793063632ac383935ea23732fc88d878d013a06049c68792a23747643cd8cbf0306446c89e8e9318aa1da48014c558e0e34ac76b8f6d26bf20bc945513da27a1da4801513da23632fc8ec8183195644f2801d11b197e060c80187990f2641e473b935c99571e6c3838c6118ba1d5436490f1251632ac9af90eea27b44f488d8c5523b21e6c3838cbf030640ac3ce85970e0e32ac25d926726ba1e64708906f243e2fdc87f502ba056430c266926726ba41bc3cc50c38f3a165c8618e7726ba1e64708921f1dae34aa861c79d0b2e1e6c93190ff1e3e487c3668e1124ce4d743cc502b8f3633b45fb901b24c63c7a62ad11b0b2e32fc8ec879b030633bc3b48c55227a14fc8158cab241e369c87f502ba27a315488d8cef197e47643cd818320561e7465f83731c2140ae3cc859726ba369c938854b21fe40ac78c4c558c56313c62a8cbf23b21e6c726837b1c221e6435290c30a924a1a89ed11b0b2e1e4c65f91d90f36060c7268cf11ffa375489e8dff197e1e741b98e109bff1e649ae86a50c2e39dc93885b324ce15242a590c321fe463478c86572055400e3ce83711c21446e3cb8cbf030634ac19087929b1713346c54cbf997e1e3c88d82d305aa39f43c690031bfe48fc801837b0eaa37d291fc7991f6a151432f923e9bff446c16591d90f3637fc3838cbf05a60b5473e878f0f1a39340c08f9120061d541bd8827266e446c65f82d305aa39f43c7878d0f26400c3aa837b1bea1e647da85df234e1e5a99bd33b266e48e46238797079245c487d8fb50a92463493350fb9bea1e62911c5050f2137fe2a28dff244639348ec879b1f221e4c65f911b05960b4c16a8e7d0f1a400c87d818106f615143c786bb20e637fc4dc8b67161223c46bc89071b023afc7d489c51ade490c88289cd24b236247d58e372502360c7ce91d517f6390c3aa875721963ed49418c710bbe33346aa8fdf1f05432e6fa87989c871e6c839898906f639ac72189cd0eaa2e444138e370f1e43cc48393372472432c68c8c4719d605440ac8797152a33ec0b193071546357c4bc8fb315723e6c5458a9f25ea4c8c8c7924b0cba43d474991e697f732fc88d82d305aa39f43c7878d1c9a47643cd85450d7641cc6ff9223201d37fe8018e4d197e1e3c35d865f1df1400e7268181030647643cd8f91197e446c16582d305aa39f43c690031bfe1e5c5fd8e731dae15149424e738f2e165c3c786bb0f1a47347a393110dfa39cc74f853b0aca413c82e4bfb85961e5c2cb879b1f221c1c71786fd1a323b5c69a8bf51b4639ea942d17b250a01f467d8bfb234537fe3c98321197e1e3c88d82d305aa1aec72690031cfa1e341658f9123b21e6c0c181810a8a41cc83a8ef9090e01f4208900f0a92152c29f8dff195a1bdc2ca81f706021e441898e2d241137fe7448cfb23462fee68c8bfb21b548269048dfe995b32ac65681f706020c4c69850038a8a32fc3c7911b05a60b5435d8e7d0f1a0b2c7c891d90f36060c0c08e4d20e6400c0c08c471c9a32fc3c7911b05a60b5435d8e7d0f1a41cc8ec879b1f220b2c8d18c130f2639fc606911b05963e448ec879b0e0e1bdc0fb911b21f60d5467c8793064205fc6088d66981b1e649c387909827488c67550038f2e165c1e3900f0dee1bf468c9002988f39fc68c914ca447446c16982d51cfa1e348ec879b0a9614fc8f2511b8ed21e7265fc0a3014239ec3b4879ca00739fc76b8d349e433c5440d8f20a1f7152487d4e018642446287dd0fb0f1a027404d8e7b1c0143ee2a58e0105aa0b4c68d878f1d6e1aec16590fb0aae3e448ec879b0306060472690031a3243ec7c891d90f36060c0c08e4d05960b541698d1b0f1e32fc7f986a90d4a1a7c355911b098213343c992230f320b547c8879b1dae311c9978bf51b1d488e91185630aca304c70382f706421e5c2cb86fd06f61d440a8922702b21ea473d8c0d17ea2fcc3c88f251dc61c5461352238f1e1aec83987672445446e65f86a90d563fcc16a82d31a361e3c75b86bb0596346487d855723b21e6c0c181811c9a15143b3868b0d1a446c7c88ed705ee364c19087929b271e3c35d90730f2e35842cb939507921bf499b8d9319ce1d44780904b218e183c10f511b8602446c22a8eeb1cfe34d2801d1a50a8a1d843b3907320063b5c91c93952259400e3c786bb20e61e6c18083132006339c88d8791076a132480790571e323c8491c8749199e15dc8638ceb1dd639fc7c650038602446c1d787909c031da43ce4c27984e3122609cd19182638049c44cbf85aa0b4c68d878f1d6e1aec68c90fb1f2247640c181811c9a32fc16584cd23b21e6c26082d505a6346c3c78e7d0aae393482c86bb1a323e440c181810a8a1d843b392231dae4cbc5fa8da31cf532fe65f8ed70dda0c0469a8e7f0a8a0c4c3c7879b1dd61d843b3905710361d248638ccf1a6132fe16a82d30aae393468d878f0d760b2c68c8f9123b21e6c0c1818102fe32fc73f8bf51cf6489c1bd90030dfa16542c78ce70a8a3be4951865b195a377463690f8997f) (ReplayFast.packedGroup 6 0x44147d65061939a434c71b8d70a5ff3ea46f9d0d3138e35ba6c4c7971b02241c3c9803d055636246f94f4d9e9a1e4289bd2f5252a3ac45f68f949813423c3c953399a321e4c0d28da2a553247c24d891c9ed33da43c8539585724e546e94f3397c23cca6f3cde725521e4a9caccb125153b862db85c31cb94b5667b92d49e233c443cb51278592449a84ed187213a3b8475c4d07863e341a8f5cfeb23d54aa61899008a5e71e3c01e92f2a6db487c8058799048e01849b6521f86aa0d443cc857b0f353de63108f78a70339dc34c4de598b237949c0513d8d7639728f4c0311e2d447e40b8d209b9b2b543cc8feb1b9931e663c8f5ca6074c0c88f92f4a2ff45fc8f4879ca68f474421d8dd89e3b1da48764fe386aa0b2c1a35295a5ea4a549378fe2a72706cc9c94d4b8f32186c6a54f4d9e9a3c72710c6bd1c413a0e0fb80ff264145ce1659172a2771e3421d913aa19343247414f9d8f361c647245359a42239ea670c321270e39e46c78798989f1e446298c4f0e320ecc6704f8981423e228bcc91f123a461c8bc9230a1070c4c186879b0f22157c8415173848e45ca843c793007a45326d8cb670f3a2e446d89087057e4d627feca970f2e3b9c7d94d899af623c46c08d89120d3a2e41592b4a41b441497d510ba21648aa6eec669192d48be30b862d0f320d547484fb18a3606943ca52659b8649946744cb58f261e443b4938724961e629c9c3292725391e7038e469eaf1e343cd86ad0b0a40847ab8cb519d5427e5f28bdf0f3a0b446cc4ec98f363b2484f8f0ca0031e6412790009f5f3ebc7d8926f15453c4601e83211e2149f63cb86bd0b26499c7ae4f5f855601ec0ef8f5e9f4335ec7d04d89818a01c406152dda2223ecc5518e1725b93cb63cd85810e0a3c86790879a97d72fc45f58f2ca5674acc3c64e038f1a3a247014d9f9f221b246cf4f0d9e1a1e6a90acd811af6242470688f29ecb16242bb8f64a5031a948724bf793b227ba914c20b1501482e8e886172415430673b8e329a931d346a4529fa4324a7a815ce7b269931563cc824706aa452a88dd23125e93e6e4dc8e371f3532ae3b48793030232ac3c6809d01361e7473d938c99571e743c98cab0146028473d911a995732ac62a902a9c9b1a948ecc40308c932ae3ce8cab23b2060c0c08e4d02fe16348608cab0bb62a542ec8ec5248648a45fb8b4d0f3a32fc8ec8b3f0f3639346cf837305aa0b4c7488e7d0b522a0468190d3138e35bc483878f2502270c8f08fad16121e4c3ce83730b522a045b38b911cc2151481c89cd208e38dc90a8d8922223cbc09f879915a626e493e922ea18343047c882d505a639f46ee924b0f3143069148d9e9bbb1e3c3cd86a51bba15242a585450a7e40848608d8b1a1a0f247538790a4532fdc5a68b910f3a47643cd8e611a06434c3c98cab197e2cfc0c181811c9a05fc60387f504a6091c584879915a63b1491486a5248637744e38b670a92151429f8d6f241a06040bf879d2452060c12387990d4a377465585db18a948363cb8a95241a16342ec8a8120723a2c3ce81830302028c68d8e7b01d63db47fe813d02b93a2e3c789071d1638dc4e69105208e05447d6816701d639f494092151b1244449178f9d1b0626e43a68403268d2fde3c981830f3a0c6c1658d2a9b8f46fc5fa8dc6995732ac3b4879d05aa0b4c73e878d17ee1a94726913d243e1e3c2a2853f20424aa41b98cab1f2244f43c787690f3a0b2c16a82d31cfa39340c0818323b232fc584921f17ee1e34352853f204215143b3879b0ec24e545b38b4d120e4a0499c8a810a92152c60489071b023afc7d49243138e270c8f090d31ade3eb45c8879d0f261e6c7308b3f1b160dcc98390c11e5e160c56991370e9a4bfc6c491111f621e4470b9387152a40f48304c0998121d9c3b0853f0a921e3435291d90f36060472687471d2a48a494d926707f246346d98ea5218e1c7437c4c098f36402c3c78e4d18123e446778623231a30cc75286f920a60c4c6a787909813499c6738c09075e1e42954cc5d255144de89b8790a6731e6c3c693390b524cd43c84bf78ed240aa90fcc552057492c3cc4c558f261e5c9c38790a57b387c3cc506195464bb289eccab0146028473d87690f39400e6c68228a3bb0a7c8ee520386e6480a9c1cf911dae0b9437e4ecd9f22346417486f6a5b3073c96c4f2d9b86073c796517386de45ca709ce130f3932ae3c9818319560c846955357a6ae1e72655c76919561e3404e8181271938467088f6b0f3218949064cab8ed232ac04e8181271932ae0c18d2b1956476465f8b3f0f3639843b4831b169a23c46bd8ebf1f521e3c87989072486271c88289cd21a635bc5848b67152a1e5c3ce8b911b3e091c71e879915a62a044c492811f5a48546c4879112f24444551922f1f5e3b3470b8bed270532ae051876922361e7265fc183197e1e4c65587970b2e060c65f87932006028c8ec879b1a563b5c89e911b0d921d54830513d8ed21e7288dce8f1f1541861b990609fdb0f1c7f65003a0061da465f911b06e6384288dce4d2236060c65f8d2b1dae1e4c19081810a8a44f4346853f23b21e6c95e809d27194af63cb85970f1e1aec3c692bd18a9400e3b4879c990b321487c513d8ed21e743c98cbf0f1e06041b98e111ed61e647da878d013a44f47c54c558f32))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c9c3924b0f3147968f290410ed21e748ec80ff0bba32ac95a51e5996a1e5a95ac78f00f64ad2820c7690f3a1e4482091d918e2155c2a187690f3a39dc746879b23ca355c7ee856b13ee26244bc89091b024d44540879109922cfc584876726822e445b38d7d1a4639fc2f185cf152a2ab47bd90c1059643f40818d98a0831e5c9c38799048e41027bdce61169a434c6f98d6f1a3e3ecc4e68c951ef64bec65d90d9249e278c975936b13aa48cc5448a9f25ea3ebc6a48f858f322b547c251d9a3b21da43ce5351a6a21e428ecd1d90f321da41239040a56b1e3c1b98ef70276411a6b4c2cb1ad147663c893870f2e476423a8471079234fc95a843b0d4a45fc69183730a861da4924879b1a5e3e449b88c3919cd4ad63b4879ca3b347643c787910806155c95a876924894ad63cd874d0992368469e51d98ed21e729a8c4c926a134f603d8373208d45fe8bf8698a277406c9b853378d4a10ec2ab93372275454e8a98d3c98eb31d48ec50d5846a43528eccc7323b14c5e91993169a27362473d4eed9dda2d9c689536d8f3207441a78f3aa34b1b348d24eb38d9a4092629c13d02b949fe5f3927ea63f360c9308a81258e4c7c76f4c5198a2314c75952df857e0b2c96f879aa613273471b9308a66f031c7264c219dce3eda8bbce3722ed48fe4ea91979c6e48ca8f5d1eb232d38967728ae715d542c603090b0a43f461c6af4c578ed2411280eca89203947662ab91d8a6430afc9904dd79b1a338486f4e6f848e39ba62cca8b1d8d43c668c90f0a2d71e5c8b5879b201631646298dd70f261da462b8f8720a216c4679921f0f32091c3ca80ff1c4a4744876819503224d3416a923f1bfe477c800828b050e369c9468c20a43f1e5c8b5879b20161e6462c8c5318ae3e1c3c9876919e6487c9a682d505ee4cdc9b6878e9ca31a7c728516b8f2e1e4c3b4879501fe33cc62c8c531bae16c462b8f8720a238940d2916b0f1a0afc07f925322ea3fcc352900123694db662c8c531bae40643cc879501fe315c7c390510b6233cc123936d0f1a4ad47f98d2b1cf240048ef8c15212239ec6d3828b050e30841858311210237645fa8bf31a6a36fc5ff90d4a66f1e5468d90baa47f1e5435e86890f1e45d485d4dcd81fe1e528f5d1eb1b9937fe7f986989ddf0ddc77752258636489268bcd110f214c1e9838ee70f2d40a69b5926f251d33963cd8ce52052038c68b50c3a6823822949cfb7252649be9378a9e9a8b1e3c01c8d4499c301cc1b4816d02ad38863c6842d23c54a463548e449e271e5c11682a71e2534266ea84c90f360d3c68453518f221c649a84d7b9af64a444c48fa0a50f0dec1b886fc9d973b2c3c94e11a4c2357c7044d158f1e241c8798d14a19f25e46c04ecb851a0a24765521592f2360a891c78f0362448a659cf95258d47b618d8e78a10f1e4c0d590869caf1e4438c8e569d6744342ac8eb2992b3e648824f619ec219dc3398cea9fc70dc47f1509f8f3a427c7098d2b04aa4dda72bc3b31cad3d3638c84c9077231dc7a65335a4c60b9492b4c799cee07dc3cb86b918f134de4e68e3713aa4dba75dcebb0f2536066c0929113124d0275dcebb1a6e469c9258798a41b35e49064ea59afe3e646b791051d494cbe366932ea5272aec949533d95764cf2947cabb251d3ebe55c933ca3ab47547d75243a3aa2a92888d1111f5d40768888aa4a5b727b496d4d039a0627126f9cd03138d434e68190d29f533ea44e24f999f52271a6bfcfa921a5347668e8d7e9b0734746c14d859a3a270a6bdcd7b1b093afe6bd8ebe9b0336046c24c338e3230ca7b2cf6519cd49969328798a72b3e449ca510ba2161e52917d22f0f3949f662c927ca64307dc99050bd857242f26b2d2671ac946565f391949ad735ac7cc4c8199021e329c2d3850f2d3d460fa8f509ddf06bc7775245a48a1e7261bc1f9186d37966298de49b131e741b982551d213bf6691807d016e3bf2864d0c90f192fae0ed8bea9b171b346c550198b4e406275dcd031d7636244fb8df29d771e443c98d371d2a2a044bc8ebb1b02242480e92d10f3a205c80e8797248635ec99a88f322fe1a2c64a879923ea0afc8f64c958f2e1af42d4879d1c1e48443cd8e7b09921c6464a8f0d1966485280ec9071b02490a659c3bb2116155c1e3846d196639341fe83f70f32383c3cd8719203640726c4cd89012e32d48678caa9b131e4c69b879d1d2a2a0407f93750f1e362415f90890f2e1af41b98e109b134dd43c780ff0f2214fc2a5854d1a6e1e7474a8a810f36132438c8d8923d24a1c710879703ee46bc6705287a50e1e4407f81f720c64e1c19091af1cf61e6418083550542016c8615287a5361e5a861c2111ecd38868bf8e20a66b36046bd890911e61aa47104db39d8a1e5a6c4c5c70b8a3c5a762c6bd195530ce264900f0b0a1d34375512f8b5a189c8974df39be630ca90ac5bb1b79365607f8d949a6f1da469b4e578f22155472b4d378f263a54540879501fe34dc9218d81242a3b144838797035607dc6c44d3793f2340c6f98d371b664bea906cd6f241930ce69b8db325f53a9697d8d36a41b483469b4db3938e44128c6cd811d7d4a6e07f819326ea4186818878f0d7a32aa74ace9513ee347c681906097ef273471b8bf69d2b25e46be8fa91d2a4dd43c94e95920e360475d8df3138e) (q (ReplayFast.packedGroup 6 0x4a042d992471b4234f29abc7690f3a4d643b4879d048e376e3ce83551e0d30e63b4879d1872376c9ab82d305aa39f40d280ff206530e69ab879d057e1e6c3c884c90f1a155c1b98ddb034a3e4492587990e9a30e4352840318a2491c7bb902d26e2339a9abd3571bb603fc69583210f2e064c96690311d8a1e3a9abc7690f1a4d5c3cc84030f221a9462893870f2e41543a6879d099215546ed80ff1872491c6d08f6d028e34f48304d579aae45f29b6cd2926d941563b490549d770c7c777515f89ce457a9b6c29d26d941567aa879aa44b0ae41bc81dd05da48926edc7691bb542869a08c569bb7376c3ce90a104a6095482a50a18f3a0b2c8225055a6ee35a26abc62524f5376e6ed924b0f31376e3c88ddb0f361e7461c8d57248e33b482a82551b2e39ec76c81491ed9355e6ab8907231a1e449c387971bb61e6c5b38c3923ea2a0454a874d0f3a0dcc73084c9167e428475d8b4d0aaa2e444fb90cf192a4bec888924f231e33b4820824716122b4c70b8f77205a339c88f8d8b1a4640f497650418f3a376c3cd918f208233b43c8938724b61e5c35e8c39089241147c8874d0f3a0dcc264855521ea04fc7bb904719ce40e49359024a0ab1e741b990551d2239ec03c813f208d49ae691926aa31f1e748c7879d06e639ec6c48079027e411a8c7d0451b2e3b640a48f6c9aaf1e7485093490f3a4b446cb8d56a4b71e74850878f25a245547c58f6d02923b626abc79d22aa41126edc79d057e0dcc6ed4e05953e4bd45f48bf1265141068208c569b8f410462b5227a44e371a63bcc771c0a355a850d0a10ed21e72850d0a10f2e1e3421d85570f22410492d879b0992463c3b4924aa31f1e6435284030e9a402c62892471b420dcc69e90471eee1e3c03e902d19ce406c35e8ef91a464dc296ecce7205a457a92dc769248942863c893870f321da492551c3848e0dcc6fb4f4d83963ab2903d0a92432481a7f8cae71fe23ebc577526f95ce3ef47dc8aef1c3e2b4c9494faf9f5e49bc99e4e8f952a1e5c9aa8d1698df2a2c54f9302a3b34da494e4c9193c6059c4f04bf197e22fbc91a4c7398b631749834c6598c631949834be997ce2fa491a4d179f6e4da49494c5798ae1da43ce4c7792f235ea796c2fd24ae38ac7c88f2ca40f481c6af51519c2e4a4c7dd919f22a1315e62b8c77078e345c3cb4c7798ae31dc6398c910f1a1e3c3c885550992476487c831318de13949688c3919ce33bc73d90091d1e369a62bcc91234e1e5c62b83c91e9a0afc7c891a70f2e402c92384490e9a1e341b987910aaa13247428f7719ce40b48e190a11a3233ac94d84011a42368492d4f4d91e61e347a68c9118ae25e46bd8791099215548d3879720160f249238e610e9a2a0473f8373269a2b4c7bb901b19ce40b467891c31a324b7408187691f154b763b492dd1f163dac8c78bdd1eb6447a96ed0a11cbe33c42aa91a70f2e2a545b388f31d7e1e3473f8d69169a1da45c88f8b1ffe2c245ee8b3f1d0a27dc88f92dd19d61d843b3856308d611c47b8905a9eef0fec7bb8da125d1315e3c6878f25a23a3c62b8f811cf5315e6cb8c56a2ab39ec16a809300b2455268bcc7318ee0c840fb87910aaa13248ec90f91a2e495a63cc59718f13e164bc8d7b0f222a046c28f8499231e643b4924aa7074e0c8044ca79c0a27527a6cf4d194e1d34648900b1e5e326c3c88e5723ea406c15f8c331ef2408a797c3730ed23cba648cca70f2e4e1c3c84ca78f32091c1b987691bed4e5e3c88555214a488c9cb84e51e3645c47704f4d9e9a1e42633c6172279430e3c889792152430a820d34106360b2c8208515213d41069a0843b2082405c6b44f0f8f3a1d547875337a52a2b6a80cc627203148fe4e6923e9c0b25e46c24d51857e46ca69bd18d192a25e46c28d36a5bb325475292fb25b94e0e9c18300a6834d043b4879ca6834d048d387971aa21af43c78e050ed2100c2ab8e7f2692448c99b8c671ffe1e6c8059247194d3ffe15f8cd104aa3ffa6a8d341234e3544637879708761a943b484030aae0dcc648879b0e9a402c92392b918ea34fc03e879b208e36842648790994f1d343c787910992368469e4c758bb2177c637900b248e1d341b9843b0d4a31d420190410aae499c653901b19464c3c881852ca5731a9421d86990c4640b43c84d518f2e10ec35287690806155c73f8c910f36402c6a89247257233b463383c90fba03ac72692b30f1e3e2c06382d322a5354621d86a50ed232443cd8373080641042ab8d51223e32ac0d2818f03264acc633917f0876100c2ab9041223e35440d2818f03264acc7c98c6717fa0dcc73f8e771e6244ec6778d3f1ada11a46cb93490f1d44ee89d9266a2ff45fc34c8d9f26e23432648c2bf1dd245fc7ff4cb98dda3c82881d1031972411c675807b19214d063cc876924954d669689358a5734ae49234fdd834a32fc0c752b9879249543c74c718eae31c2820c54120813e166ab8f8499bb337495c4d5793aa465a95ad2f5267930869aa8c20a5272a24949523fa5d648fa98ed2eb263941de8d88db098e31d4472751d998ee31cc78d51e59f2635da7c2cad515122a7c9498f85260644dc8548f94a527490c94950418ed21e4482091e508e21da43ce91d918e239dc21d8d230a861a5474690770f36499c3ce837320364dc49258798a083) (ReplayFast.packedGroup 6 0x436a84fd24b0f3142863c887690f3a428418d82cb213d4c7e854931ea14342843cb8c390b2e1ae43b4879d25364b447b285110a26499c8268e7926b225e49ab88f30f2e428461c85970d723d94288851324ce3d744c48fa10e3e1da43ce904d1cf24a6c0d88f491af635f47cc9105139a2d345b38b911cc22a0474a8b090e9a3b94805914721ca151c9238761249a332c8a2932d15a6381497590a921b2464c2908e071ec138164ea8e051ffe2cfa9acc79926b241ba7b0c7511ec14cb63ce8e7925a24d649088645265a369c7644f65a6ae3d94484929b11e642845a687971872165c35c915518721da43ce8e771d1a2cfc4bc8d7d26ae23cc6bd8f99253643447b289091b0a47845a68b67172239845408e95161206c49ba876923861e729bac79915a63b944e689d51c0a4dd44fb5155a09a25e43b48d0b0f322b4c61c8ee50ed21e7473c8b911cc22c248aa8fff167d45566bd90d11b0a27344ea81b11afa3e648f092d116ce2a0474a8e0513ee03fc8aa8d2a9c0b2a5454092fb2222465c5448e0522a13d9694d90a10f2e30e42cb86b90ed23d9427385b3209a3d246db911d18721d9c22485550b2e1ae430b8c670ec2332c66e93751a41447668587989ecb30e43cb876708924a6c96890a10992165c35c87690f3a3d943cc8617201644748e5901b205a3c8c68c81b11efe32dc8268f5d1b6e319c69586f10d46405c2b18473265533762b1847319ba4caa65bcc39223a406c8058e771dd232dc8044f7f9cf601d402c8151066e3dfa685d2d10f3a39e46c7935906aa3c1a7b2c769249532de85c84c90aaa165c3a68617223a472c90e8e85205a3c8c3778ddd196d4a6e94d924d2536144c3cb851124ce30e42aa90a126ae165c35c8f491b6e3d9467687690f3a413473c8d0b1f223e2a685d0a10f1e112494d85130f2e14449338c390aaa4d5c2cb86b91e9236dc7b284e71a1600c467687690f3a413473c88f3169a13248708a811d2a25e46bd8d7d1f321e5c3c78449220a4bec88886b90b2e144c288926713123d244e6890716ce13243b48b910f3a39845848d8f1c1e2cfc9858f850e9a319c3518645206a3d8a7c2cb3f05422a0474a89791af635f47cc910525f644444e68a950f2e2b5470b8f850a5242c466481cf25e143863cc874d0c2e319c87086a31996150481a8ecf1ffe487478f8f6309e64144699821706e608e48e391951b4d3d96289851124ce1e3c224901b248e45c47b2900b0a8e44f43b085411996410c83a8f590d661ad46418def1fa23f5c3098d53238e43e40678cbd09514a6e3cb929b1d4e1e5c61c87690f3a1ae42cb90a11cee413473c8da7131207f49ab88f30aaa2a0474a89f723e2139c88f8fff0f2e1e3c2cb86b91b6e2a044bc8d7b1afa3e64224910525f6444448387691e9227345a68b671722398459f930b21ae3e447c550d78f2e1e3c2b187611a461da43ce90d71a32368a8f8cc390f2e42843c784491d4e1da43ce86b90b2e39dc8268e791b4e33bc8f884e5205a45c4805904b21c240028f8cea70f2e30e43b4879d0d72165c8508e77209a39e46d38cef13ee1e3c4c481fd120e4d5c4798979169a2d9c2aa8b911612447c8f887610f1e158c6918cef20362a0474a89791af635f47cc87970892441497d9111120e165c35c8db71e9227345a68b670ed22e443ce8e611b1e383c59f930b21ae34646d151f18f322b4c8058fff23e13a9e61c879721421e3c224890726ae23cc4bc8b4d16ce13242aa85970d721da45c8879d16123a34753879915a61d3430b900b223a40b48f88ced0b6641347a48db71a16319c87087611cf200c466590351a6e1d9c3ce8563221e3e446cb90449a6f4a6c69051f1a05a30e4772874d167e27346bd84c90f2e39845408e952396406c79184cd1d0a26248f88d37222244dc94d89f6a26f35ec6c289d5152a1e5c54091971512454454f9136a21f443c8289057042d4c2e54a8a81249e1e5c5848ccb26164aa4872936b1f09435e66e90d69d4f1da49255357a14213242aa879718724d5c3c78ea71c8a3adc80d8d9118721e5c85093570f1e3a9c72285970d721da43ce91cd1cee07f48268e791b1e369c7bb8fe100fa15146f44f778ed21e746c787970f1e3a9c7228eb7203613242aa8f77205a339c88f8f2320de348c93e51cd8f2e4a6c61c87690f3a132485093570f1e3adc12387971d4e406c21d91cd0206344480b8d231eee339c791927d06aa3c1a8e6d0a118721da43ce879708764734288851324ce457c7bb9246a39b42849ab8c390ed21e743cb8e8d0f1e132435c8eb71eee40b48e68d2b24ae3e44873878f0876155461c8eb70542339c8168f23099a447c78c8c7d1a32348c74f83551a4e33ec6d28f2b025631246208f209b231e643a6861708061a9480591cb1b2214b48168f23099a4a241da8c9e9c8b1e3c21d85110a26499c8b88e450a824e1293ecd191b4639ea9c2c45720e93a9e27385b31d4d47363c78c391d6e42843cb85971dae47349c2901aa39b1e3c61c8eb70ed21e5c85086b9239a10ec26485550b2e3b5c8268f4724fa499c8168f23099a447c3b08ddb05ee47a438a9311190a3a7a8f4d1e918fa40cc8ab4f7785421e5c8058627209642c2642c3b519094c463028cdd262140ce3048e9ea6af10ec3cb84c90aaa30e43b4879d26ae1e643a684032016))) (q (ReplayFast.packedGroup 6 0x43cc7d485970eaa3b946e993951bba34649838fb3139a2fdc71b81a524564bec8068d1b249e1e444bc8163120e44849b592071a3a4c245448ec72606262496d526fa14249ba893c7951a3642ea982d3051d114cbe3cc8e1f15aa23c475f89b922623344540876913f2347c7d487930f1a331c8798799265e241c6c0910525f6444470b89c10f36373454a8f9f224e2d9c88a8b09169a2d044e68e3713aa48cc544929312f22a7c8908d8324c24c0c56d91611b9e37dc96a8eaf1fd5445666387930f361e3488a86a50c424a9480a51159f3e1e34663842f0d7a1e4c3b4879b0f3244543ca80ff0f2a0694071879903a20d744158f1d236a3ba46ec81411bfe301c7b351278f361e640e891271d1a400473b90b71d15331e3b48cc6985b2fa4616919a99cb038c7a14cc78f1e1e4c3ca80ff0f3642ec05080a31de2331c8da50058f360c348028ce506360ae40fe8306a65f1e5485d80a1265d33467cf878d1c1a33429bcc0ff217933463b48cd0a43f26e44e68e37243d33463c9878f0f2a03fc3cd90bb0142028c7788cc723694cbe3ca80ff0f3642ec0518ef1265d449e3cd830d224e33428ffd1ff26f246b2861c97911e21e348618d20a43f487c9304e9b834a3a6a86fc19121bd4a6e94d8ce89edf017c0bd829b1edd4bde1bc81a501de058c97b4f9f8f263e7c3cd87971b9a1e7268ec9b912f234746ad4d2d832a34b26e6c7691b9a42227cfc7971f3e42bc3c893870f2542be3cb87930f3642bc3ca4f9f8f3645b43cc4d5b9c6e48ca757ccf51d5d38fe4e692c7214a41b491a4faf95d62fa4970526fa5ea49ba96dcd8324c23afc7d4910525f6493c68e92db15123ebc7dd8b4d16824b1c56e8e3f22c238746ad92191f3d4af6123926498fb09f413c8e90a15f07dc19082bf20c93a0e15f8e82a2633ea46b74eaf97d23aba96ad2d5226138467298ce6a1bf065486f4d459a36351278bd1cf257d4296478878d0f1e241c8524d1591e234543c64eafa58e26e47578ff91e2d32464dc90a7255632447084d5b96821e6c5a691b124d235747e58fcf1bd63e8c6ad90af168631f495e9198a5634ac46754d17952a1e5c97d924f1a2e32449194c6f98de2b6a8e4c3f9239131f68cf91b124d23f2c63e8fcf16b22d6c6f582f50e223e8c8998c569bef46c45a08fbb23323f0c6fb513196b244c416c816325a54cbe88a80e323693d3e126824f220d42968798ede9e2f382471b92609fc738345404fc996ce3f245a18fe31e2e2d348528e611e9d476654a879723b23b7a852ce61229d3f265a18f171cc2453c7e44d219d72360a6fbcb410f362d0c78b90af1ab63e8c6fb8dea9fcf466473490a71fce3fa27e6caeb1f99373e70f8e3ea14348c4670919a9f933f3c5af8fc91bd5426e7d18dea9fe3397c84b526f951249bc7f88c7ca67f0c2c99f5013a026426c6e1519d92f235ea90fce09243e485276dc0ff1ad140a69b590291db6467271dce3b21421e6c15f87691d1a07f46e74e3f9f76458463e5247989e37aa639caeb18e64b826c0c9791b01447e691911e9f9b3f3492351af9f4637aa6fbce271b1f3f2c8a78df11699315e8cc8d5b168642ba6a0cb43248d4d4654a87971f664da48884c7da33e46c47e392691f9e2d7c6f58fc99ab63e8a70acafd1c29424e8498fc89e2f424c5a9514fa29e3f22923d14f16a5342e5788b029f7b2bbc7de4d7195de2c0a6bfcd7f1ae135be6bf8d6ea1a7434c6b74d799af235ba7e7cb8f1f9d3e965c78fa49f472e3c7d1520597223f3a6e3cb911f49313e5c88fa29dff343c77f52118ed21e7296fcf9125bd44be18e9274a47710d491d522f8c5248ba628cc510f19447e88f8794a24f449c3cd4d1d9b0a347261bcbdb186d30866108e8e9b0b35ec6c252dda21a4b72784ce171f75446e88d8adaa1431da43ce88170f22428461c8f090d7644bc9088c4f0a8640b46e39204989f484485087910aaa13246278c390ed2342c9c3912f248e3c24190879d102e1c6478b8c7d00624d447c882d5057e350462b87690f224e1c3cc879d0402363c1b98df698af315c08191af0076027471f8d21214a348c675932f22e242ca62bc7690f3a0b543cc8d8f06e637da9a8c7910aaa4d4462b871909923c5c7b48c390ed244bc35d879d0ece205c627876121ee33c407d80eb26fa3b648b88ce71cb639dc16d8ee1227a1044786869d1df21d246918e4f1bc5484661c90a10ed2342c3c893870f3244bc78486bb06421e742aa84c9189e1c6401e8ef324223bd46ce810509ca42649bf902d1c7e3cb48b88f91238241ec9cb4d9d8f22342c9c387990ed21e749088ef31dea00f485087190992155478b80311b3a43de3c88769270e1e643ce90f71b1e0d547834f099e12342a9cbd39719d541ee3c883b920f536761698e7b26ee3672685c7690f3a1d9c40b90a10f22155426487190ec230e43cb86b90b52342c80c85971fda3d2481681050a8618ac8e084111b8e48048078dc9209a35848bd8dbd090606c42df8f1b197a14146f08dc122521d4460d8ecd2719342e61c90a10f2e35d43cc85a90d721da43ce878f0b2e371c8268d0a9e931e442aa84c9189e30e43cb9019248e165c6ba87990b521ae43b4879d102e1c649a88f1718ae3d247ae8cfd0b72388c9008e0f0c5645c480d8cb9234942868508791270e1da484f529b80d6) (q (ReplayFast.packedGroup 6 0x4dbc7d58d83266247543cd8e61167e2b9c9468e8f1c2e26247cd8c6f15d6342c58491f69a271e5c0fb83211b1a4a348b38e93269600ec6894d6b8f1a1a943c7842f23c61e6c74092bf11e23afc87989071b023e648828d7f1c6e27344dc907d26de3eac6c1933123aa03fc7308b3f15ce188487492a50e2e1c5438c8e01266a495c99f8a810f2e2a547478b4d063e1af48558e1725c22bac6858fc31f8e26247cd8d6b258e27e47f4876519564d4c8a19269032a3ef494b8e271c2a491a776ce0d15024cdc930876913f13f966109293152e38f45404d6b8f1a1e3c87989071c6e27343cd8e61167e2b9c4788d6b25c22bac6858fc31f8e3f947f4935324d23ef47138deb1dda2d748518b091cd14cce4788ebf0f1a1e3c87989071b023e648828373139a1e443c98c3917ce03fc81e81a513f243b495d923526663a9497d8195028e051409d89791a3203ac07790471ba601f403c91971b4e47548fa924b205648ec676933f1a0e1e6c39f84c90f1a157c21786a5257e4e548f1902722de45ac75e84ef1fe9341e62a8d2904d2341a8facb4d01fe1e6c264878d0abe10bc7308b3f15ce1e6456986a523ea1d3495f8bfd23c62a04807902725261e5c54a8e1721564b845758d0b26523e448248e2f0e2e1c545848e3523ed4ca617f8f6d0d924872946c1f7204f1e6c07f8e01204e418a9b6c31726da4a32803d1b11f7349a47de4da98f1a0ed46d44ebda2d647e2923cdeb2146491a6e3d19f2362371a7abc7191ead3b0e5698b3f18de2bac68591b124d23ef47618deb1dda2d74851919926ca397c7ce8a80a23739845a050d3a1a637ce8ce8df29b8f49a48a78dc69dfb4aac7c792c31cce0f1c2438efd208d429e84b8d7115ee2be48538aeb0d0e446a8c1d2b523063af26d4c4871b514c7698e91969d7b4ad475e90c6a3c32b9c70f91e11dce3ee29b2cad326c946168c1918517e22fa48039328a64b316c9924d7f939a38dc6bf4c77939a31da9b4c79501423762833c43920cd444e95a9112a3c32a543cb91e11f724da485550c7952a1e5c97390c69d471e6c3c686a527163a8a824c79b09921e342af8f1f2092403c1da90c89cab14bc8274fb391e246747d0923f21563ecc9639183230a466c72a836919c238fa7f3c9cd256a4c1c863533798b24cda84ec9cd11e246743c6923f213a31da7a8c2c704a63d4280fc78d085e407a7ddcfbb24424a3a9b2d36518c23f9a637ca9518dd4d96569879923324d947f3ca951fce1e5a99eca97215539be7f5930d1f7a3b0c6f58eed16ba428c7378b3ea48f2d74776515997e231948ac4dc79f7a371c92350c7a56a4da494a4cdf9c3e3eea653cd81194d47de8d88d5d1f8e48148fb8deaa72b4e543c651f7a4d23ef462751938cda464a889cdb9236135ae6b59113151647da671cce319be431a785cb611e153e965af8fa49b8f2d7c6e34e2796be389a7decb5f1e15490e5459242a40b2d9c9024fcf96ce3f3a761cb671d854dae9b58fbca51f4a3c7de4e179c2e3ef27dcd36b1f7147869478fb89f774a3c7dd4d859b0a478294ad29526793ece94a8adca5eb4bd456e4fe59fca4762960d2c10f35404e8098792a477146491d52a19f564d42628d2fb241a4d427c4c24f1f11419e833878ca6271e643c686a50c2e10ec886cc7b22914ac695887989bbf1e643a6861f1bbd366e6cd910d262539c63c68799080639c462892a0a5bb499c96e50c391e225e47d089cd1372430a98fca95263e1e5a983d3071f293b463c9879501fe0c6c69582cd1da1359639a85190a2e47e42bd8d64a63f4c7c8ec529d8f1a43cc478929c9dbf464c3379140a0cf0ebc8334ed19da21e4a7f1cc211fc64a4a801c2ab007a07dc8014ed18f2a03fc7689126a53b4a7476f8fe39fc62a5a916c793205203bc0d292f724593c3e18d80ff057234aa67fc3b51c05431e86386b719fd42765f690a9213946de3ce86c9236d36e65738e1f212d360e478878d0f1e241c8798d82a42b1e343c790f324294b062c2873d258137f63ce8dfd1b723c3a70cc79d0eaa1b2439e861b1c3147fe0ca91fea60f2fc4632929e985b2fc4616539588064aca6e9cd8513a949be2af84c91b4142d621790b5268d40a60d29272a5e7474c21792f2a26339843cd526d99a246c27f5cfeb24d9334670f9160a04332ac8a150738f1e1aec8394ed386421e4a813cf911a9d401616982d520092f9e5f39026a00b441c9bcc7951a3642326a2c1a7269a3ad416982d51a8a40aa997d1cf0ab2476a813cbef204e1f7496150c3a4c2487c67d90c2998f331c922879aa60b3a2438693049f3f4a043cc4cc78f1a331c7cf8793265e4de43cd521591e2241c90a53798ed21a943108795254a4de27cfd32f198e1e347cf87930f321e6c15c831b061a0d7418390051cee092402e8ed31d15445616091b2a5774aec3ca503d834a40f2997c78d265e1a94663842f0f263e7c3cd91150ed21e5407f8621254a0c3416082c3224e3c748e790210f224afc70e8dcd152a33445408e3713f226e447889071b0227044e689d524662a2454f8ebf2262347c7d4910525f644449279029032a06440d28301063e0afc5b38b09169a2d049378f9f198e1e3499786a50f361e4c6e68a950ed21e5407f8621254a0c34829911505860b0415f88f11d7e26e48988cd1150227e468f8b671612) (ReplayFast.packedGroup 6 0x38dc3c6878f21e61e4c48389cd194e4dbc9508a9513f248cc9aa8d4f23c22cfc3c88f5715aa3a3c6dc8fc31c3e398481e8d6b0f3a2b9c8768195161238348d88a81229e42ac7e78d411bd60ddc7d18be724693d5e54a8e3711e226246f98bf70f1a1e3c8798793120e2734653936f24664d546a78d6b0f3a1b2421790d3254203fc352873d1d0a478c8a08e8112f24afc7ab8f95266a2a048638b4d1b722c248d890a69a9f35ac3ce87690f1a1e3c21787990d4a1e4c6b5879d0c421e448f180ff254a4cfc56988f121a637cc5fb8e3721e6241c4e68ca726de4a840d28a9515ce27e487692bb246606547478e171a9e42f47158b4d063e2c2470692fd21422a0494c4d4f95ce23c44c490d31be62fdc71b878d0f1e43cc3c98907139a329c9b792a115a627e49198e8f1c2e10bc6b5879d0f32188435290ed032a03fc95d87911d024afc8f18979254a4cfc39e86c9034a2a5459f8e851eae4cd46a7914115022d3492b8f95063e31bc97e90a115d645849638c691f863fa294cd097215646c497092989fd33fa470a4f579d0a3d5a99ac78d0d921a94310873d1a9e4a9499a4d41834a453c7e78deb1f463ef49348d41169a46649398aeb02be30b4970526f8f3a1cfc364878d0806402c93753199bb24c6478180a10146051c7788f44a4df47e49378dbb06f6055a849cd41212546be61c89f91e1e2d348d750678f1a1a94833509b9f7a3e9484d5093a236424c5a68df12261385670a911aa35f2a5470f8d6b15ce48cc7478db9236246ba91ad2351f7a4b847e651afa23649a48cc8fcb15d63f3c8d78b5916b60bd4387871105e63ac49629316a5332bac94c4f4197ca3d0294cd1991aba446a649cfbd1f45424e8498c92a14f2a549278d6b15ce1e6c59f8e61251e49a45698fbd23c23e8c8cf8deb1f8e3f3a851cfa31b72401a88dd30d1f963f3c6f58fa31e173ef4785911b21454a3e54a924f21563a3c947919f1f8e3f3c6f58fa31f7a49a485391b099273f3c8d7cfbd235d35ae6b58c930f2e491494c82bf06a2396412a830d1ea2441c72d52998ed21e52649cd6b057e324c6b582bf0f263ba49228621057e0d443c68e5924a61da49ad825504a61e5494c910a99274d343cc4ffb8f32091c15f8ffb06d6324c18683510f2a03fc68292bb26da0c12682c29f032a3412640c78d0ab20ed46408e53205946ee3cc824706aa1e5c0fb832126f64af489a822b03b6073c02e9167007646ea6b5c3731ad61e4c9778d3d266641b43cc8769249541b66b5879306e64bbc69e933320da4e1c3c8506d9ad61e4c1b992ef1a7a4ccc3b4924b15a61e3435288f11d7e30e44dc8fa917ee10ec92a8d1902ce417c5a6906d1c6e35fc4e6879b1cc22cfc573879720161e447408f6b04aa094c6cb8b0926ee369c01b87610ece4e2c9318f9126a233b48b185491f264094708535193ee4bec7d59351233a41f49198e8f1c2e467c7e392051bd6313c7de92692362425c89984c51e6a140c2808e98a4c70dcc6b5879325de3dac12a8da71a7a4ccc3cb879b0ed2094c9bb933f1612402c9258ad311e23afc61c89b91f522fdc0af905f169a27347308b3f15ce40247b692631a5625e4188813926e60c7c6bd931515024bf483e89f71a2e425c6288e171b8d3dae6b5879306e64bbc69e93330ed21e449258ad311e23afc61c89b91f522fdc82f8b4d1c6e35fc4e68b3f15ce3dac7488f9105a604e44c4919d20fa4dbc7d59351262a27dc9198e8f1c2e4ab467a8e37137223c48ce907d2466492c3cd8e61167e2b9c584919f1b623f1c8d88ec3212e32444bc8fa0a55b41b457392ad212e41da98ac0ff26294cce1b990ed224e04e412982d3068d38862f485e30d3141de7e18b0920ed35ae6b58e210f32492c3b487949c4323c43c6878f120e360475f8d6b13ee3a947cc910525f638dc4e687950f2630e44dc907d246647541b98be70f36398459f8ae70d4a1e447109387240e1e5c999924b15a63a3c70b9121120e360483e92331ae22bac637921524c144867e1897922424c246378aeb161246c48a78db1240a38f46f58a81189e4d9475053338ed21e52750cd411f7935ae1b9879317ce40f40d28d6b0f320d549a6824705aa3a844788ebf0f1a1e3c4838d811f3244146bf8e37139a4ccc4dc907d26de3eac4bc8d83266247545738d6b15aa1e6470f92cb048e492c59f879b16123f8c8cf8db923623f248cc8eed15d53a863cb81f7064236349bd8ea122ce4b0c89a87e90076073c02e91ba9ad71e343c9878f0f223a040d280ff085e0dcc3cd86a523c64afc8078d6b15a6492c8b986c90c4243a489f92a50e2e1c5438c90b924ae41443249053063e46249598e351f2646ac8b4821b053e346465281589ad70dcc3c98be70f1e1e443c686a5085e478c9038e81257e25e481e923526661e6c6b58d1326661e4c81e837317ce48d43c7879112f21e34352842f23c6481c6b588f11d7e241c6c08f99220a35fc71b89cd137241f49b78fab1b064cc48ea912101fe1e6c7308b3f15ce1af46b48b4d251a3a4c81f934b1b123f9471e82d51b4e39ec5848e17150247dc84b8d7125563bf457590bf266e32ac4fc921ea51b1e4c07f83730f1e1e443c6842f1d024afc999903d17ce48d44bc86a523c6481c6b58d69169a23c475f90f3120e36047cc91051afe38dc4e689b920fa)))) (q (q (ReplayFast.packedGroup 6 0x36be3c88cc509924a9c98d878d0abe07dc39987370ed21d8c3af87931d064df407f832120c642d4700830105a636bc89387030f1e45bc3c68eab1caa41628b7d16f20923944841508d85fe42340518e7a998b4c6c3cd8e830f254a9e0fb8f9120c61e4a992cd4f0f1a3184992531ba6361da43ce531b9a9e1e743aa878d26361e746a792a70f2a0aac0fb878d0f2603fc190803d198a1e6c8db86c90e7e148c2929165207a4bcc75d91230ec61d7c78e8c2b267e495c3c88145028e06548d68d291cda3a8c6229278a6371e643c98cc50f221e6c83386c91bbe4c6a662cdcd0f394a9e3ce87690f1e1e4c81ec79d1b9a1e540d2832101fe353c3ce878d085e07dc3cd91b70d921cfc29385230a4a40f43b1875f1e3a4aec92b92750f2206546eb92a71e3e39b46628e6520a2456c80f4d718f2a434e6e690d30f2131ce9218fb718b24cdc84accdf19a242526dccdb918e542568cf91b11f8e49a490290949cbb1ae430b8e5ca12b3ef46278dea98e742ac5738c729c4b4b9c84bcee725c14d8e9b1879c98e731cc62e90969e9b04240838f4d220d420e1da9082a6d72b4c7db87991f764b849b58e251dca4252731c2551cc5425e5738ad30f32425c6b88faf1f1d38ee71d8792a6cf0ee49b34c7395a64a4c8558ad30f32425c6b88c731cbd47de5a68e6123ed49b662c933719be49b260bc319182d49b69368e24a6d72b9c95a936b1c4a46c46dc8d7115a64b8a8acd2e122b24cda71dce3b243538968cf909aa2c345847128d0aa52b316494a5193a3263b7a8dbc79d0e7e46da705ccdf1c15489e07782e7244d382e8cf92e124da426a7c3cd4f0f3a433439f86dd236e145c7c34c399cc2426a6b5cd4f0f3a359686687431aca46da8d9c2bf236537f63cc87970f3a353c3c68fb5219a16c48fc8dfc9a9f353c6b587690f39353e3c98d4f0f2a30e43cb82ab03ee382c1908d6b0f3a3bbc8b290df1e39353e3c98d4f0f3630e43cb8d6b1b9a1e726a7cd4f1ad61da43ce4d4f8f26353c61c87971ad637343ce4d4f967e1e543c98c391a9e387c3c6878f21e6241c4788ebf1b023e644bc8d8525fe27e497d8fab1ffa398454b8d6b15ce273496c8e371ba62b5491992cb184236e47e18b092362453c9bd8b4d24d23e946f58fbd1f454dee0d28c390f2e0c840fb937b03c640a497b8e9b01de3c4c0af81651d8208ac178923d0f4e3a1c8ff91dc9a9f30e43cb87930f321e546b5879d1b9a4b6661c87971ad61e743c890d30f1d4bde61c8797064207dc9bd903d1b86078c97b8e9b05c64b6284dd269229e426a61ccd6b0f3a30e43b48794987330e46a78d6b0f3a37343c94c399ad61e743b48d6b1872353c155879d03ee45943c98321007a3aec78e90df0452077c7799126987330e46b587690f3930e661c8e1f15ce27e4478878d0f1e43cc4838d811d7e3a947cc8bf725f638dc3c989cd1312329c91991d51ad61e746a7879121a62b549658979085e069481e832101fe1e6c3648e61167e43b488c92bb24ea3a040ca8dd7161238347f1919f150236e48d88d4118b23e5486190a9243213248b790dd1f8a3a241fe905920a2456a869c78d085e1e6c0fb873d21a530e63c6878f0f261e6c6a781f71ad61e743cc873d0f2210bc869c6a523c6409c74092be9a9f1e4c07f8d6b034a353c869879b198e0c3461c90c503a24c62862c79b061a331c3ce878d218a414498c50d39ad61e743b487931a9e434c92981a501fe376489380a11e81434e59f88f121a637cc5fb89f925f64a846a78793161235ac730905f169a459475d80ff152a2b9c8ed92bb032a466c85187931a9e3aec8b280ff23b6065495d919b239e25e43c8878d034a4d1c59f88f11312434c6f98bf713f24bec9508b091ad61e74730905f169a01ec54a8ae70d4a1d8c3af938b227e1614540924f213a23c46f98bf725f62a549278d6b0f3a1b2439e8e850c421e343528fa1167e434c9508b091cc227348ce8ae726b6478c2d9914124de48fc4dc928f2156429c70493091f662b4c8c1926ca13b427494790ab214e444c56950a38f322b5470f92cb233e3f1c851909d1d1e36e48d892691f4a37ac7de8fa2a1472c247308d6b0f3a1e347068a811f9e493c6f58fb721454276484898911e225e47d0909d0f21353e54a8e3711e226246f98bf70f1a1e3c8798793120e2734653936f1a9e331c61c89f924664d543cd9225169a2d0486992a11ad61e74876879112f2473c83491e1161238348cf8a8121563f9c6dc91b124d2363c8d7878d085e1a9495f91e3192546be56a91aea0d31e342178d6b15ce1e6456986a5257e41a48f18e1d15022c249474c939f9e38746498dea9a9f35ac3ce87690f26353c7ab879111e226248698df317ee38dc3c6878f21e6241c4e68ca726de4a8454a89f924664d548f08e1f1ad61e745738979260e1e3c3c989791eae353c69680ff257606946ec879124a60c34478898921a637cc5fb8e370f1a43cc48389cd194e4dbc9508a9513f248cc9aa91e11c3e10bc6b5879d15ce1a9431092a523c638ac8719115063e2d348ba90a1161238342d98a8121563f9c6dc91b11aba446c8cc8aeb25ea4c7c96389b91f2a49bc0399206a60f2b547478db9161238348d88a811e1e35748558b4d2236466457592e1260e31ba912c79301fe0c6c912922c9eaf23c48698df317ee) (q (ReplayFast.packedGroup 6 0x34aa77bcef724e240843c887931a9e3f7407f878d216a1e5c2cb8d3d2406492c7aa81391a321e6462d8f6d0d4a402c9408f91200a320491b92de9def40843c98d4f24e203fc3cb85970d921d5476d8ef7014639ec6958ed70de6346492a4ef7a4e21e4c3b490baa04349c48108193012e480c77b8e9d183a042416987691f1540867829271a4e21e5c3c786bd0f26064c810921aa4e349c43cb878f0f1a353c3c9916b0d92165c866875501fe3b6c90787930f2e49c43c68d4f1db603fc8b5878f085e1af416a82bf066a0cec19c8e7b1b4e37746918c5d19ea0f1c24381a51df639ac03e8fdd1c521e448e7813719fe3fcc61f520f9a563b5c907935f0dfa32c47448e8b01fe34ac76b87970b2e1e3c21786bd078e31e47a38efb18fe10447ee8ce7239e379a745d00f269a4ac2691c0ff0f1a353c76d82bf1bba1e6419c87550b2e18a4364878f085e348c7458ff31bba1e6419d83351a9e1d5486685970f1a18a43c7842f1dae495c3c88d35081e325c1478c551e761ccc39b8eff20a2407a69acd4f0eaa165c8078ecd034a3b5c69a8bf50ed23762691d20f0dfa34648079073192e348c1478fdd02b204dc62a501f9852339a745cd4f0eaa1e3c3c6842f1d161da40d28dd90f222fd480f8ed70bbe4c948788d34a03f353c3aa85970c521b24907935f0dfa32c4807901f1932325a6eecd4f0eaa165c31486c90f1e1e3421787690d4a3ed46ee87630ebe06947818791239e4afc9c59237251549c63cb878f24961e643c980ff24e23e4416582d305aa0afc73e878d1a9e316c2178fb50b2e06947ee8791239e4afc807923723fa4b7c94381391a3231f40a85271a4961e643c9927124a22b4c4fc80ff25762a0490d918c9cfb064c73e9142a31b241c8c68d8713723ea407f878f152a2c243c688f11a9e43cc35290711dca3ed476d8d2b254a3ba48828c51063e402459f8d1d25f60c4474790ab1e1247dc7b6916106964d82928c7990f1e1e5c9288cab24163ed47b9878c9957486c6a752718f2e1e3c92587990f263b6c22480ff1a563b5c93887930f2e1e3c35e8cab0326450a938c78d1a9e3ed435287670b663ba4938853f0a921d843c8938b2392499c80d8ca09c370d5470d4fdd81fe3f748764e498f3639247699118a68b39247c890629e2709ec7899344a46f39dc76b85cd24ae48da62dcc5b256149b662e8cfea52b4a549364c17a20a31428dfd1bf182d361e71d8c64a6cf1c643009366998f319466352b18f32353c30b878d0d4a31946638c6118c64ac2675cc65198e353c8078ceb1b0e47f28a4cc65198e353c3c69283229233ac7548607260133fe67f878ca64b353c3c786bf2649319663292d70f2531966a78c650f321e34352931b0f2e4c4c3ce8d6b1a961da43cd8795061a1e4c0d280ff1bfa4c643c75313a6361e5c6a786b918ca1e6430b878d0d4a4e043c993130f26377c3ca8edb1bbe353c63287990f1a100c30b86a51cea19a498d87970d724e043c8855f18f6403c63287930f2a03fc3cc874d21da069409d814720ae3e446ca8f6ca6273a343cd50579a9e4c6c3cb859720ae414c8fe4ddf9a9e31943cc878d0806185c3528e750e9a377c3c9931b0f2e1ae49c085970aae4c4c26387070f22419c738852d1b4232bc7599341034a366c07f8edb00fa195c37a815b1d9a43fa9a0c78d18ca1e6420185570e9a353c98984c70d4a185c3c987911ce236849a0902f223e44229a0cd4f0f1a31943cc874d0aae100c98984c70d4a185c7388da10f264d048168eb71a7a1e3a816cc650f321d343c685571a9e100c9898ddf0c2e1a9498d8797205a4b747388d8a98cb31943c992d78f1a10ec217878f23a642ea632cc6525ae1e4c07f878d0f22157c98d87971a9e1ae42cb8cc50f3a1d543148d65061a07441ae90ed034a32540a186a517fa35ac79487630ebe4e0498c93830f1e1c3c9824c9595aa4b5c6b2835d03a20c34662879d18ca27e43c980ff13124c6c3cb878d21da0694929922b0286051464a830d26361e5c6a7879d219a18a43aa86b90b2e46dc8fc85190b6237947c38dff224a4e0c6038da6992b2d0498c8f290f1e38345848a810f1a1e3c87989071e1e2d3447889791d7e35ec7cc8d6f0f224c6c54a8797139a325497d92a118ee4d5474790ab22b2337c668919f2362426c88d8b5b1fd61c3c38882f305ea4a7c7588cb29acb4c6c3cb8d4f198a1e74866862918ca1e4c35c879b236e35948fc85b1209643b46ff8145028e4212662cc6525ae1e4c07f931b0f2e353c35c878d198a0afc8388ffb0d4a4e046a84ffb9ff61e4a662d2d718ca1e4c876813b26361e5c6a786b9198a185c3c686a52702100c3c8855f18f634243c686a523c634f43c74d098f221e6c98d8d4f1a1203fc3cb8597201e44343aa86c9243a4e0a886c3551c3547f691c928723f933163c98c6521da051409d8d4f06e63154137904698cb31943b483551c354b5e3ca8769249531963b4879ca2b34c6c54a90ab12f21e44970915917e2319494f92d6a00b40143ca52a79a9e1e343c786bb1d3d42567db92e121293a0e9c38e830f294c6e98d8795254e1e648d3879299ff317c67f52a7a6361e543b4924aa6371e343c8855f2636353c9538cc50f263a0c07f90b51c0244346d7924aa21b1e64201874d0d4a185c724910ca3670afc8d98f4f26c5) (ReplayFast.packedGroup 6 0x38ee71d8c64a53f4a7c3b487949eab3bdc3cd529f8f2603fc6b44c39967e1e6c5a68c389a37266468d929f0f363d543b48f7d0f2646d468d929f0f361e4c7aa876903fa4b3a8dacef11a5646d40898ce4a53f4a7c3ce8eb503261da487687929efb3ad45f08d7ea53f3ad494f809b00b209547be529f9d6a3bdc94f8e7b186e1e4a94fc1f720c61e4a68dc0ff0f254b3e75a8999013a4b3c08a8dd89d6b1e346a78cc70f221e4c7c88eb5064207dc68d8755253e468c94f8d4f1a361d5475a81f70f221e4c19080ff133626640979191198e1e345f68ff919ee481c8a0858f0c52419418091e71d9a0c446e18e0104e209d413c8277238a3ce4103829d04521e9c08a8c0b1edd3ce679c81a51815380668d8d4f0c521e443c98cc701fe3ad4700921919ee373487492070f1a45048f38ff917da370c35d842f0b1e2fbc94f87551f224994749925d21de3b7466184bf23be19846ff841124ce488a8d1c78f007a421c8328d1905d2468a79ccf6f1e71479e3cc873d23cd33de68d8eb50f222fb467b8d8d1abe353c207875503ee1e4c19089991336142428792190f1a18a43af876322562fac2178ded0cc230ec2cb8f111a714a7e75a87912432331c384900f0e0a4a7c5f5cbeb2561346e75a87912432331c68d8709201e1c149588beb253d346e68d8c650f3a3ed466a8cd719a61e443c7879301fe1e3485a8eb52642331c7008d4f1f2242a44cd8f1f1e2a37542788e031aee160c74b92069f6b1e4475a87930f1a346c6a7878f198e42a490c8fb50f223ad40fb87930f1a03fc85a8d1b064241944cc90a92432331c5f68ff920e61e7473f8115022200ec9538e7b19f64a6a839d0730e121c145f5929ea0e71e4475a81f70f3a1e4c3c680ff216a346c69c8d4f1ad2331c7c890a924323fe48398c6319b233ac83987911d6a07dc3c9878d01fe42d468d8d391a9e1e3c19090651332266c28785d7034a45347668c710ea21a7c3368ce299d706946754cd98f223ad43ce87930f1a03fc6a78d69198e3e444cc899b0a1e06948a68d19247232d466c4fb58f32316c9418fb50ba2488a66cccd91f061dac7ec8770a0e7346c3c8879301fe1e746b4878d216a3ad41908d4f198e3e444cc899b0a1e42a490c9141254e41cc66d854527121dac91c876d0bd63f547c14d398f2642a490c8d4f17da34e42c7859722824a9c67b8e7f1bf1346e3ce87910f263ad40fb832120ca0b4c9be80ff1ad21e3485a8d4f198e3e440d5803d210e449c68d8d190ec24e1c3cc91171d6a1e443c9879d03ee0c8483282d326fa449c9c38799198e1c243828beb253d445e8d1878d265e0dec638911724fe1a7c6e591e5240d468e76691a31ace08ac94f4eb58f2606946a787970f221e4c07f8999133614248549219198e1e3475a8d4f0f2e1ae42cb87910f2646444cc899b0a12143c90c878d23a2464c67b92b11abe073c70d87550c521d7c3b18ded192e19843c78c8f191a3f747408ebb22ca45748c48ff7235a3fcc86a4e1b8f22464c90c92b11c361e7275acdd90ece1da440b85450f3a3bdc75a92071e661e6430b86a522913cce3ce806d1e653ad66a7878d25623ad483951938f2e1e346a78cc70f221e4c7c880ff1332266c28490a92432450480791930f224864663900f228247446a787970d721e343c98f9101fe26644cd85090a1e42a495e86170d4a4a0c2c193810c0a46cc2cb8755227e0c349c151b38f3a46cc6b48e85215a4c028c9c7990c2e1a948f391490e7a42b46b4879ca57b1e449038bef17da3fe495e87912282353c3cb86b90b2e1d54314875f0ec6464c3cb87911a9e4864663900f20e2165c3aa8ecd240e2fbc7fc807d21b5464e330867323254af63ce8355257941c63c980ff133234ac18d81170f2e1e443c980ff1dae353c2cb878d198e3e444cc899b0a12143c90c90710d722f6c3aa87690ebe1d8c9458dd9209e391c8078e650cde198464691d123112f6e3cb87910f2603fc76b8d4f0b2e1e346638f91215248647fc879d1dee2f6c5f0906f18b633aa7c8c0ff1f221b2436586cd1a561e7419087971dee2f6c5f08cef264e41bc9338f9e9baf18a43ce525d8f361b2492e4c719a9e266c6388998a4eb026c77b4e31864203fc9be82fd05a638c2911c79703ee0c8407f90b50f2248644cd8999244604bc5f68ff9034a3f7493a81951bae459c8958e7f007a04446808e9e9e231e5c1558f10a2e745cc3ce875f0ec61e4462d878d0f32185c3ce873d23ce450463289b912f235f44788d7b1f32441470c89f925f648348dc87950d92398477386a517ca2f7c6798be30f26262407f90891c024d148138fa1237e42d459f8eb9263a2d348ea8e81257e31ec751938b121232249608f97161243345409243267a4daa8b9cbe517be2f8c73d91730f2a31ac3c9517397be2f8c73d876917ca3e2a6bfcbe31c614ad695a8b4d1cc2382a8c0cef723022c2435c89cd1c6e0dcc6bf81931fba1e4a6bfc78d11e2319475f8e6113723ea46bf8bf722e60dcc7da928126ba1e3c8e881070212441c15581a700f630948c58ead03922fe28b9c79915aa0d548b982471c3e45b49a68df51e9a2d3459f82d305aa1da495b937913f237fc7a5878f120e4bec8488f3d150243cc7d5911112f2357c6b98d1d26123f8c99b8f0919a2467c8d88fc71cde262494e4ed79dae))) (q (q (ReplayFast.packedGroup 6 0x2c249258ad31c2e38ec6a78f81120e433c65a89f7137245da70bce8f1b72385c540919f0d4216a49b3908b1f72406c8d88f9d1fe132d66a78ef70f26491465a819322853bde3ca8793248a3bdc7b9927503ee38c277bcef70f321e543c98d4f1cba03fc3cb83211ffa42ec05080a31cf634aa7fec9f91c7626e46c3898911e2467488292fb0f26353c77b87991cba3ff454b8ee50f1a2b4c3ca8d1b1d062cfc9228b090f1e241c68a90f3263a3b6c61089791e123e5c8fb8e2522c13bde3ca8d1b13f2361c4c487931c7626e477b8ee701fe0c840fb92bb186e1e344788d4f233a441490692fb20c63b6c9be8301267e25e4169912706223e843c78907263a43cc8ea8f97212a39747898db2a12b490c3c78b4d189e353c3c68e83167e2c2456a909518e64b9c5408a970b5208441099291048e477c136922e986f3bdc3c9879501fe0d5461b8d7f048e46f277bd2450f2a3bdc127805d0f2e0d546688e911a9e4114136914a99a31e4c9228cd10f2938c671887949f773eec70f53319372273471b9330a61b4c347e58f0b1f454b467c092d103623db2668d2751ee54916922879aa2c345846688798a5274a4c7844e179c2e48847844cb5996a49d29a4d2d11cf64d247c54f6d9cf63db27dccb4d0f362cfc7308fb89b732b9c54a8e8f1b72385c8034e1f95aa1e6470f8f08a2ef27348bb5331a0fa4cc2731ce631ded4cc6919933113ee346c70450459cba353a7b6c3731eda41146cb80fb01d6314c7a1504786e63a4413c90469c33331c72e8e190f2a438c07f8792a1c71e446638e5d1c321e543c690e3076a317c99781a7268e4acc1fc8e7698bf1e343c890e3076a317c62e8cc71cba38643c783c7090e48ac8e992a31b5a3dd2915ccc71cba38649158792a1c71ae48718dab198e39748d491b91b6a165c3308c8b1cee331c72e8e190f2a1e348e98dd9085e41fa73bce770f22331c72e91b91c3236d478285970f1a433480586a51f1245b467384bf19523c0c7d887929e073c0c8e7938b243a414c37f50e3998e397470c878d21c6474c60450e3998e39747828791098a1c1c90e8e7720a6438c9454e778f1a39dc9404e5d8f2239743ca878d0d4a185c35c8cc70f2603fc85a90e527023e447468e211dee31845f08be30bbe4e3c0d2878f264a3c0c78b923698c339743ca87930f1a03fc85a8edb0d4a331c7c88c611dee2f845f191270f1e06948f18f03239e49b499c91009c431ae43c68e5d0f2a03fc85a86a50c2e4e048728c61198e17449be8e2120c606941698f03224e473c3c7932524da4a0a630ce5d0f2a1e343528cc72016185c35c8c5d18c21e4c07f90b521ca4e042d98f911d1a3b6c91b8e492676490477b4e5d8f261e343528e5d1cee3afc1658e3323da040c6cc4ebfa49635d45408ebf18ca23c43c686a5234e4b347d68e37139a26e44bc8d7b20fa4dbc888879108761d843b385592716331c8058c81197e2d3472e8e771d1a2cfc2cb8ee518b6345c4fb80ff22863e4477b81a5246e48e494391fd1a32054409c8c051d2132fe6ba8a810f1a1a948d38cbf13ee319447892cd25f63afc68f9111139a2d3472e8e771d1a2cfc4dc8ee512f235ec83e924b1a2f2a5471b9233215623c49668b09189e2b4c62d8d171e12467c7e38fa31f7a49a48d8916125c20dcc5f39230a12b1e6456a9094a00f467c8034fb99f8e3ee2803cfc7200d3ee67dc8fa2a00f401c7d14fb79f6e4254705538ba716331a8b9ccc703fe45ca640c7911902331a6bfcbe11afd3e8e7d192051f9d48de91b879aa0070c848015227a44e1e4a7a0cbe31e8136ce6d98df4a12f425c6374e259c4a31ba7fed20d1ff93e8e7d18dea9b0f361c4dc8d029d7f3ea44788ebf1add3ea663289b911e23afc7d44c4f9cc2331a7d1cfa31b66313a6b8cd710f3942566d9909498e736cc63951f79b6647da902cdb32409492e6d9924aa48b36cc9224e919b663a427d8cfb10f39384e6d98e129d0736cc92250cda19a1e728e8c7690f394a2e945879c9b3336cc6cc4e0d9c1a1e728decdb323793db66d98f6ca1eb36cc87a50459b664112697cdb31a5d3e2e6d98f8a9e0b1b243ce529f903e1e728b6c7630f393e263af879ca59b3afc5fb8fa91b0e26e26d9cdb30ed21e526d9cdb30f1e4b347c4879922da1e4494f8f050f1a474421d908f0f254a7e94f8e830f254a7e7c487991e0a331c39e929f0d9245b40fb878d1b661e3c62d81a70f221d549b480ff0f254da699787690ebe1d8c8b9936920764de48469005062647bc95752cd9a9e398c9668e9d0212094c7af91a11ea93c166d9878f0ed23c128b6cdb30f1e069c8b687691e0945b666387930ed23bdc07f93689f1336cc3c78f8922da36cc6a2516d9dee45b43cd4d459a8a1e3a6d9cdb3198e301c77b81f71a9e486c65f86290f1a10bc3c990ed01fe06949c990d306421e448e781950f324d348158ecb05aa40145fa8c551846343c8dd8da9230216c46914c07a4360dcc94f8db3198e1b246a787550c5202846038c0318021e4c07f81a51e4e351c6d98d4f243632fc3c990ed032a0dcc0d28c031e4e03fc600912f21a60c843cc901318a9351e3cb93391a8e3b5c15f83351bba452c89a8799051e33d42cb8e2f192e403a90dc769211e1e4a6d9c1931b66450c3c94db39b66486c3c94db3996a36ca731c09b1cc5) (ReplayFast.packedGroup 5 0x4b9c484878f189e1e343cb8a951c323d2c9aa8ad515024a548558fb722f235cc9844d7b9af638dc9194ed1a5ce1e3c9088ed0a5cf4b9c6328fa917ee35ec71b936f23a2493491989b9253e1e5468d88f113121e4c4bc8fa12612490c6bc8fab23aa03fc4e6878d21e6353c8448797218e38647dd8ad5212e458458491b11f8230e43c991d1253e1e540d280ff211e0c6c9138d2a98732d3461c930d24a63d048f59127120e4762844d2e718ca3ea45fb8d7b1c6e4dbc8e8924d246626e494f87951a3623c44c4879312f23e8498492431af23eac8ea80ff211e07dc8449079167e2c245a68ee70f26313c663936b1c7635c456a52e7a3a2493463289b9253e1e5468d88f1131225e47d093091c6e35ec919878d25ce383462c51d1a3a21e4c7478ee703ee4ad46a780ff198e46e456a8799211e422483c8b3f16122d346328fa917ee35ec71b936f11e226248ce89791f424cc44dc8d1b13f24c249218d791f5647543c68c4f198e38ec94a92e71c1b2a047068a969d1f31944788989233a4ad43c98d4f12f23e849988fa917ee35ec71b936f198e46e456a8e8f1372346c90889f9261231bc8b08d791f56475470f80ff139a1e348798fc31e1e494c7a08b4d224e241c58491d9236247ac7e0930c9f8731944788989233a4ad46a789791f424cc47d48bf71af638dc9b78cc723722b5474789b91a3648444fc930918de45846bc8fab23aa387c3cb89cd0f1a2cfc7e18b091c1a46c45409093187247ac76890a4a0f31e4c0d280ff244e41e295ad2110f2938ee71d92b4987338ec61c4d719c7635c294ace3b25294dae71d936aa12738ec84951d19c764742706ce3b1c1946e671d91b89baf38ec6eb4dd19c763742782ce3b1e094a7e71d929ea42338ec9084d7b98ca26e447889791af6273483e4e3b9c76492c3cc4e3b9c7626e46c392d1120e433c8829387248a1e5c8228e6313ee4bec60b8ef724962b4c73c8cb51aea484c5408a951dca3a0c59f8793161245dc85592931d1e467c7dc91b122c24b845f88be9230a399c1a590469cf31e4c165831b1cf234ac0818d98a5a34e1c3cb904525a21e4a9c3cef70f264e1c3c84cb59dee1e4c65a93870f2132d665a89f71b0e38ec4dc8d2f24f62a047308f812692353a730c907219e441460b92fb22ee49147308b4d1d062cfc5848db924962b4a968c07b25a149ee3c887971f02353c93d878f26934d243c9527ba48a1c642c28ef71d0649ec6ab908b1a1a30a474990f49a5f3e043c982cb06de34bc12993771ad13e063c88cb513ee38ec4dc8d871a9e3e0488292fb182e1e5c9228ef704aa384c730878f169a33bc5738e83167e)) (q (ReplayFast.packedGroup 3 0x4d5459f8ef11c72339468c8dd0a2e74b9c3c792110f2a42ec05080a30f1a474c4bc9173224e497c59f8f4126aa418c60f90869e8348443ca92e70f1e45cc8938d4f0f3238643cb9063183e421a8b9cd4f22e648443ca80ff25ce1e3c7a08b3f0f1a42ec8e989791a9e375c9aa832120c60c046188f11150248a47a591faa2e71e648b98e190f2d3c46973878f1e2248444fc8c6513723ea44788979220a4bec6bd901d241a47543ca92e70f1e06ac68d8ed1169a353c5848909189e386456a9295261201ec6b98dc5230e400a9aacc6513723ea490889f911e248346bd910525f647543ca8d1b1da22d346a78dd71612) (ReplayFast.packedGroup 1 0xed124221e540c990ed0f253b463c9897924221e5407f8ed125ce1e3c6638f051a9e1e3485d91d3014602848b981f70fd6369c3cb8e190f32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000480080000000040400000000000040008000480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000480080000000040400000000000040008000480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000480080000000040400000000000040008000480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 107, 122, 174, 182, 219, 231, 234, 251] 0x8000480080000000040400000000000040008000480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
