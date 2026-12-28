import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1538f6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x10f1ab) (leaf 0x15369f53c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2bd)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453887) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1161fb)) (.fork (leaf 0x1422744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0x11b886))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b46686d)) (.fork (leaf 0x13623c4688b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235469895)) (.fork (leaf 0xe21a428831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ae32463887)) (.fork (leaf 0xee19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10817b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213424845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842e859) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x10e1f5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x9a11406805)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x181efc2a8)) (leaf 0x1822e454899)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131d1)) (.fork (leaf 0xe21bc34831) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c62ac51883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1722844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1e43b867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1722a452829) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023f47a87d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1722d44c895)) (.fork (leaf 0x1161b3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x158880)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1be1842f85b) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822e450841)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13a2644a885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c23045089d) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d2394648a9)) (.fork (leaf 0x12a23442805) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1842e85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3185309611021c41006) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc36869) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ca32462885)) (.fork (leaf 0xda19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x14226410819)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1be1fc2f84f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23a468871)) (.fork (leaf 0x1422444788d) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7c078)) (.fork (leaf 0x1722c4548a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61b435863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722a44c889)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15787e)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10915d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x103133) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15626c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023e4788e1)) (.fork (leaf 0x16a2b452885) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x19231c43847)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf21a42c849)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f841)) (.fork (leaf 0x1c21842c821) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1181f5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21dc34859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1f43886d) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1822844e899) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14621c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1847012aa)) (leaf 0x3703e0600b916c2d04c038)) (.fork (leaf 0xfa1842e84d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15222442809) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b434851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c31827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e45c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c68861)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0x1c21842f859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23644c859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a20c02803)) (.fork (leaf 0x1722c454829) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xd618c2582b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722d4548a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 60 5 (by decide))⟩,(low h 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f84f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a27446885) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462849)) (.fork (leaf 0x1d21e438869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10d1fb)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x20230450841)) (.fork (leaf 0x1c619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x3105208c11021441004) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x119802)) (.fork (leaf 0x1ee2dc53837) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x18e23c43883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc37867) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x117195) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x63e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x114a27)) (.fork (leaf 0x15e27c4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x73)) (.fork (leaf 0x1ce2a453827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x10a169) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a2544681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a25446885)) (.fork (leaf 0x1762dc59893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(finish h)⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13623c45883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e21c428831) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x2023f4788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce32463887)) (.fork (leaf 0xce18c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x19231c24847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5c841)) (.fork (leaf 0xc216428821) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1141f5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc3a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e21c07807)) (.fork (leaf 0x1762bc568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c23045089f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12621441803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15587a)) (leaf 0x1f23045c899)) (.fork (leaf 0xfa1842e855) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2c851) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c899)) (.fork (leaf 0xfe1e43b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1a23346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x14227c4d88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1f23645c899)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f857) (leaf 0x11c888))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1e43a855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5a034)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d2344648c5)) (.fork (leaf 0xf21c434849) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11519b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fa1f43683d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822c456831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d62b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1c437867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x180efa2a8)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1742d84d) (leaf 0x11a884))) (.fork (.fork (leaf 0x102131) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19222443885) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e238468851)) (.fork (leaf 0x1e21c43786d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a31442845)) (.fork (leaf 0xea19431825) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23d474879)) (.fork (leaf 0x1722644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14224447889) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464899)) (.fork (leaf 0x10a175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22e4548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10313d) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x18c7112ae)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f85b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x10b133) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x109145) (leaf 0x10e201)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43683d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc21742884d)) (.fork (leaf 0x1622b454891) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0x380400610b816028020) (leaf 0xc458123c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13a25449885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1422744c821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c648a9)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2d452835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1857032aa)) (leaf 0x1171b9)) (.fork (leaf 0xfa1842e81d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19e32463847)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23645c879)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c50861)) (.fork (leaf 0x102a03) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1141bf)) (.fork (leaf 0x1c21842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1a62cc4a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x9211404805)) (.fork (leaf 0x1722a444829) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1822e4588a9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2344280d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1d21c434849) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1d638c35863)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1322540c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1c43784f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e22443883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb0559232)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x17d6f32a6)) (leaf 0x1722dc54899)) (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e23c43883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32462845)) (.fork (leaf 0xea1a432863) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc748b9)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13225c0c817)) (.fork (leaf 0x1131ab) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2bf)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e23c4580f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x70060)) (.fork (leaf 0x15229c43827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x107169) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744681d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x19231444885)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x188709610)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c434831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a2a452825) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae32463847)) (.fork (leaf 0xee19c31827) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c21842e821) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1f5)) (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc3a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x6a0940a805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(prev h 61 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x181efc5f6)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19224444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xde1a433863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d45c879)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe218428849) (leaf 0x15229c14827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea654a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c236464859)) (.fork (leaf 0xfe1e43b857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15229444829) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1822e450899)) (.fork (leaf 0x1722d459895) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 59 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x158900)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x11c808))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1e2304588ad) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045c841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f21e434859) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc708df)) (.fork (leaf 0x1722dc59837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1548f8)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19231442845)) (.fork (leaf 0xea19431845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a22444788d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f07e)) (.fork (leaf 0x1722a453889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1d232454889)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1578fe)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x108133) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x128820))) (.fork (.fork (leaf 0x107145) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x20238450861)) (.fork (leaf 0xfa1d43685d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43b869) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x184f022aa)) (leaf 0x1101b9)) (.fork (leaf 0xc21742681d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1922a448889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434831) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc788e1)) (.fork (leaf 0x15a29451885) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a45c879)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8a1)) (.fork (leaf 0x10117b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfa1d41e835)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1101bf)) (.fork (leaf 0xc217c28821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f236464899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x3205404805)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ea2d459895) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x2b7)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x43)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d234464849)) (.fork (leaf 0xe21a424829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6785f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1c437867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x119882)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x18e29c47887) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1aa32462885)) (.fork (leaf 0xea1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x13225c49887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc216410819)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b468871)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf3)) (.fork (leaf 0x1722a4538a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x2023f47d87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x1762cc51893) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x188f0a612)) (leaf 0x1762cc5589b)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce32463847)) (.fork (leaf 0xf21c434867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238468861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe21a428849)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1822fc50841)) (.fork (leaf 0x1c21842c851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f21e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb21240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744c891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14621441803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1736df5bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 61 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1558fa)) (leaf 0x1f22e454899)) (.fork (leaf 0xc21742a81d) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1151c5)) (.fork (leaf 0xd219c31847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c688a1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2c821) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23846c859)) (.fork (leaf 0xf21dc33837) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22e4588a9) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61ac3182b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622b4548a5)) (.fork (leaf 0x1722d459835) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1e43a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xf21c434829) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x11719b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20230458841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3205c0a813)) (.fork (leaf 0x1d62b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c230450899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1922a444887) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xe21bc34851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c62cc558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462885)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1151df)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2e859) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x10c175) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0xf61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422744c895)) (.fork (leaf 0x1141b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x18c711620)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1131c7)) (.fork (leaf 0xf21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe21b42884d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0x380400610bc16028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xf21d434859) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12223c0880f)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a25442883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(prev h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x15687c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2a452885) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c236468861)) (.fork (leaf 0x104a07) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x820fc1e83b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x118a2f)) (.fork (leaf 0x1c21842f821) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a626c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11221404805)) (.fork (leaf 0x1d22e454829) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be1842f81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1141fb)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf21d434865)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1c43782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f418821) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1141a1) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63b4758e3)) (.fork (leaf 0x12e23c44887) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31e4194cca90653322464c401b80360ca61818c9a8037006c194c2ff1915006e189801b803631ea189c30106270c4c635430186020ca618f8c5486030bdc180c30118850bde17a82f785ee309a17acc1f05eb0b04610417f82fe333a009c01305eb0c0c17ac2ff05eb006c17ac31305eb0c7c17ac30105eb338c17acce505eb333c17ac02705eb331c17ac0e505eb32b417acc9b05eb322c17acc7b05eb31ac17acc5505eb31040bfcc3302ff2da461a40e5999e039664f80e596fa3282013cccf004f32d4013cb83196d004e01380138626004e00d80138606004e17f8013863e004e17b80139996004e6668013996a004e65b801382fe004e62a801398d6004e63d80139916004e64d8013995a004e6578013993e004e64c80139912004e63c801398ce004e62980138026039661380e5987a03960728c328027307c009c013184105fe180817f85ee05fe620817f988605fe61a817f984e05fe0bf8c20804f0bd4013c303004f0bfc013c01b004f0c4c013c31f004f0c04013c2f7004f0bcc013ccb1004f32cc013cc9f004f326c013cc8b004f31ec013cc69004f31ac013cc5d004f3154013cc41004f310c013cc33004f30a4013c0270653302c6084313863e0c4e1898c56863f312c18fc2c318990bd618182f585ea3272181cc8f0607000c64842f585fe0bd617a8c8c85ff31fc17fc2c519010bd600d82f585ea31f200dc32900370c4c00dcc6d003731bc00dcc5d0037315c00dcc4b0037006c62642f585ea0bfe1948c7085eb0bfc17ac2f518b50bfe18182ff85fe3122181c31f06070c0c618431f86560c7e18f8c1c8657410c195d04118110ca617a83298626316217ac2ff05eb0bd462342ff86060bfe17f8c2e86070c7c181c30318350c7e820831fa07e301a189c2f506270c0462242f585fe0bd617a8c2c85ff0c0c17fc2ff18310c0e81f8303a07a3012180c2f506030bdc61542f585fe0bd617a8c1685ff40f417fd03b18050bde17a82f785e6305217ad03b05eb40e460042f3a0720bce81b8bfe85df0bbc7f942f19fe20bbe5a28fec8017002c75042ed80163a7a175c00b1d390ba60058e9a85cf3a64005cb3b1d290026004800b977a002a168c00905a32eec00540078012001e5dc800a800b0014003cbb5000d0b3e00282cf9766001a166c005059b2ec400342cb80120b2e5c8800a80070014001cb79000d0006000800396ea000a164c00105932dcc00142c780020b1e5b88002858b0004162cb6f00050b0e00082c396d6000a160c00105832d9400142bf968e0afe59e8b56857b2d1415ecb3b16a90aee59e82bb968e2d4a15ccb3b05732d145a842b79406002a15aca0100150a6e4f1800a85332784005429793ba002a14ac9db00150a4e4ec800a8523275c005428f93aa002a146c9d100150a2e4e7800a8513273400542879396002a142c00b050b27140044277801609de4e1800884e7002c139c9c1001109be005826f937e0022127c00b049f26f4004424d801609364dd8008849725a4003424992c6001a123c961000d091649a8006848724cc00342359256001a119c927000d08c64928006845f248c003422d9242001a115c91f000d08a60038229923a0012113c007044f246c0024225800e089648c80048443001c110c9170009086e003821b922a0012106c007041b244c002420b91ea000a0fec8ed000507ee475800283f323a400141f791ce000a0fac7a3000507ce3d0800283e31e7c00141ef8e26002a0f6c711001507ae387800a83d31c2c00541e78e12002a0f2c70500150786381800a83bb1b7400141d98db6000a0ebc6d90005074e36a800283a3199c00341cf8cca001a0e2c663000d07063308006837f197c00341bd8cba001a0ddc65b000d06de32c8006836b195c00341b38c9e000a0d8c64d000506be3158002835718a400141a98c4a000a0d3c6210005068e30380028343181400141958c06000a0c8c601000505fe2ff800282f717f4001417989ae00220bbc4d5001105d6269800882e713440044171899e00220b7c4cd001105b6265800882d713240044169898e00220b1c4a30011057e250800882a3127c004414b893a00220a4c49b0011051e24c8008828b125c0044143892a002209ec493001104c62478008825f1234004412b890a0022091c0090247120400541218012048623d800a8237002408dc479001503ee201800481e7100400240f187fe0012077c3fd000903b61fd800481cf0fe400240dd87ee001206dc3f5000903361f9800481970fc400240a7878e0012052c3c50009028e1e1800481430f04002409f877e001204ec3bd0009026e1dd800481330ee4002409787620012049c3af000902461d68004811f0ea4002408d874e0012045c00501170e940034089800a02261d08006810f0014043c39f000d01e60028079873a001a03bc00500ef0e6c003407586f60002039c1f3000101c60f7800080df05d4004406d82e60022035c171001101a60b7800880cf05b4004406582d6002202fc1690011012e0a280008093029c0024047814a0012022c0a30009010e05080048083027c002403f813a001201ec09b000900ee04c80048067025c002402d81220002011c08f0001008603c8000803f01dc000401b80de000200cc06d0001005e0358000802701240004011808e0002006c03d0001) (ReplayFast.packedGroup 6 0x3de421ec43d1ef5135e7ea84d78a023f5a26ac55504f5134e52884d394a613461288b34899f2cc4267c6c7099f1b2c267c233099f06dc15d44cd8dea1336375810689970b3c15c4491800e1242264c0fb0571131e27a84c789da0af2262c837166d130e33784c38cfa0aea260c2cd098314d41db44ad966612b63c984ad8f3612b615a809689572cd4255c53704a10d061a08b3e894b1a94252c125166d128e59884a38dd61b2a24fc9f7093f27ec24fc49f167d128629784a1972a14aa24fc389067f0cfc59f449d91fe26b224dcb3309371e4c24dc79b09370ad424dca1d057d0cf659f833d867a126e5d3834087a30f6c1e8c3d1057112661eb8499879a0ae224bcb35092f083c12c44959ec612560028f64892714fc247ca5d1669123616e830e89172ce4245c165060d12261078b36890f139c1b44485943e2b5a0facb0903eb2c1c0fac1f50907082c5a740978ed20afa019c033012f11fc04bc09708d905460a882bc890318e4470405980b2120630c8b2e88ff039423fc46d08ff028c23fc0cb057111f6510847d89d62d0223dc16f08f705d4296447988e611e65d680e488df14b4237cbaf0a51091612282ba88d325b415d44618e7a0afa22fc0b7166111764f5845d93de0afa22dc76b08b71dd415f4459968611664b689b28733242c1ccc3991685115e2128457935a115647f8b4088a302dc128444f9686113e236844b883a112e20c844b9662112631f8b4088871c84221c717057d110616882bc88770f5421dc3cb057110de12a8b3486870d0c59f442f967210be101830c882f40d4822400180023c92205c0011e4510160008f208807000478f440180023c72197c32f1bb10ffe1978dd687fb0cbc6ea43fb865e374a1fcc32f1ba10fde1978dce8027004c6b24127824e353a1fac1271a990fce0938d4a87e3049c6a443cf824e351a163c2c71a4d0f261638d24878f0b1c69143c5858e34821e1c2c71a3d006e00d8d148783006c6894301860233da1dfc30119e90bde17b8cc0877b0bdc65f40c1818232921ddc0c119450c0e1818c9487730c0c64942ff85fe32121dac2ff190504b60968c74825304a463143b38252318218fc31f18a10ec618f8c4e85eb0bd461243af85ea308a179c2f318250eb61798c10875740dc5fe43a9968e297a1d3cb3d11590e9659e889287472d1c3e543a1968e1f22193cb3b064d096612c8b34807300e4597439f8f720e7e3df8280873b0b4c140439b920e2d0a1cac733072b1cec15f437f968a0dfe5a4837f94a6151a1becb39061502662368099813211c21bdc0d706f702dc1bdc3d302090de659b83798d460de6555883286ef2cf41bbcb2f06ef2d041bbc32511210dd650d837589720dd63b083678e720d9e3a282be86cb2cfc1b2c90306cb24341b2cb4106c30c5419c435f94a20d7e5298254869f2a9456d405181aa01460288108866f13cc19bc4fb05790cd659a8335816e0952000cf190003000478d432f9b960cbe1648dcc81cb11bc5a1401b8602006e67d801b80360392180c2f706030c04197401b8602006e00d8cc885ef030417bc2f7194d0c0617b8301860232aa060cc9f0183328405dc0bb01832cc4060c67b01830304597432f998a0cbe66d832f99ba0cbe0138cbe85ef0bdc197c303192d0bde17b832f85fe321a17bc12d05ef0bdc63b412d825204b60968c6482533174094cc5f010b0214094cb31025319045994085810a04a659781298c7a2cca009c1270027004c6a841279a86049e1658d448027004c093c01b024f0c04093cd3f024f34ac093c32b024f049c094ccdf0253331c094ccc9025332d4094cca90253038c64f4127858e049e0098127825a049e17b812785fe049e18081278606049e69f81278656049e6a081279a4e049e18981279a26049e67c81278252049e632812798ee049e093832f990e0cbe64b8caa865734b4195cd2b06572e2466743139a5a0c4e69583139a020c4e5c78d02824f04b4093c2f7024f0bfc093c303024f34b4093cd2b024f33e4093ccfb024f339c093cce9024f336c093ccc5024f04a4093cc65024f31dc093cc87024f325c093cca7024f327c093cca1024f049c189c6b9166104a6674812999ce04a669681299a5604a662e812998be04a609483138d762cc2009c2c70027004c69442c79a360b1e1638d1c8027004c189c3010627006c189cd1706273464189cd010627340c189c313065732a4195ccc906570394195ccf90653339c194cb8b19d103960728cde8627340c189cd010627327c189cb811941006e180801b803632ba180c30106270c0c64c430186020c4e17f8c8886030bdc180c31318f1004e096801285ef04b417bc30118cd04b609682f7863e314a096c2f7025b0bd4096c2f3025b30f4096cc3f025b30cc096cc35025b3094096cc11025b302c096cb5f1819004e009812d860204b6189812d803604b6181812d85fe04b667f812d81ca04b666f812d99fa04b6674812d99ce04b6633812d98f204b6644812d993204b6657812d999204b6654812d995604b664f812d994204b664b812d990e04b663b812d98ca04b662e812d98be04b609683298d7a2cc2072c01b01cb0bdc072c31f01cb0c04072c31301cb0bfc072c30301cb009c072c0e5065305fc194ccad065330f4194ccc70653314c194cce10653319c194ccc30653)) (q (ReplayFast.packedGroup 6 0x18ec310425181760942376c80f166909463f58251831a094236fc297057d1b7606182b88db72d0c36dc9b10db31b1c36cc6cb0db3092426146d785a60c3236ac1e7057d1b465a186d182ca11b2362c6a309891ade4b689b08d670adc15f46ad837a13120e0c1bf0383070426246a996661aa638f86a98c6e0c4a34dc4ab0d37019c21b469990a220e2308c041057117de34e85f78d460aea2d4c5f7165d11c604284718c6e11c631f84718b522cba1e0c5ad165d0eb639183ad8e3a13421a5c47116850d165a08345881e0d16300832b868a0cae1a58b4c863f2cd418fcbe50fe10c4e3c98b3285eb2ccc17ac7690f310bce37882f38dea0c1a0bfcb3102ff18440bfc13b0253045c15c412782fe335a009c0130037049c00dc2f300370bdc00dc0c100370c0c00dc2ff003704b400dc12900370c7c00dc2c7003730e400dcc330037006c17acd3b05eb34ac17ac3bd05eb03a465a42f385e60bd618082f580360bd669d82f58656335a179c01b05e734f4179c3c905e734ec179c3131a1d05fe0bf82f3804e0bce1de8cd882ff05fc179c2c705e730e4179c31f05e704a4179c12d05e70bfc179c30305e70304179c02719750b1e17a82c785e60b1e1d582c797f60b1e5fc82c7875a0b1e60582c796b2303200dc2c70037006c1e0c3bf078333a41e0cce707830f0434ccd010d332e2c681468b96661a2e6ee868b8f62376a16bc69905af2cdc16bc68b05af2ce416bce6f05af0b5c73646999cde1a6642b8e6c8d1739bc345c2e51cd91a2679f8689859a3d02343cfa30d0f001c7d2467b9f7219ee25c8fb68ccf3f04333c0091f85199680b8665954e4052331cff50cc7198c332cb490ccb124c7fb46639fea198e5298ff68cc33ffc330c55b2001197e10782548cbb2c2432ec5ff04a9196e20e8ada8cb3094459a46579d46195e4418ea48ca73adc329ceb90ca722a4329c89d169d19463078b4e8c9f034c327c0d5169914c6298864f8f562ce2326cb370c9b1aac326c7bd0989192e598864b810a192e31d864b8172192e05a8b2e8c8f2ce4323c2030c8d0ac61588b368c93011c15c4647860e2ce2322cb350c8b0944322c2590c8b150c322c2130571190e1608b4e827b14ac09ec13d0a4d190606483b6897b359c25ec73f1ad112e625c84bd897a19065a4864193f22cfa2f9c5f3165d18f62ad8b0886870f7c5a4433b86760d0e5ae83428c730c7c094462d969218b61f2857a8c570f7c23646298c2a17ca313cea30c4f22347524625841e096204fc09f04fd188e0418623818a02e2310c0b90c3303145974611966218460588611821e04ea303c52b0c0f149c303c1710c0f04f415e46058a7e181629b8adc8c07241c4d64601968218061b6860196c20dca2ffc8410bff083c59b45fd89ce17f627485fd88921e4a2fcc5390d99095e12b8b348be305942f8c0ad0be312642e5c5cb0be3035c08045ef968617be47d85ef92f226c2089cb35022702bc21b410d821a044e08982b8833b2cdc0cec2ad033b011c1584197833a065e0cb82bc8b9717042e5c0ff0b972ddc2e545eb966a17ae107825685cb0b942f5c843166d02b606780ad815a041a2f4cb390bd30b7418445e79132179e45085608bcb250c2f2c94d0575178659c85e182ba0c1a11acb25046b285456b411f823e08d625282b8843f2d0c10fc9b1043f08d44d6419b9096066e422819b832e066e10f828280332d0400cc369003300641b941998332066e0cd8b4c826f2cc409bc1370bc32dec09c45df965e177e2fd85df978617d22eec3691681176e1f28b48835b06b415e45d98da22cc22e9cb490ba7035c2e9c0cf0ba70ae42e9c5350ba70f742bd45cd815a172e05f82b888e711cc5a145c786d62d022adca710ab7156c5a4413f827e2cc2046c08d0b59171601d82b88b8709fc2e1c7bf0b87088c59b45c1820217065ad81048aef15ec2bbcbbf0aed16fe2bb8b488b7b1c7459945bb966616de38e87928b6b0abc59b45b3943e2cca2d6cb410b5b0c841b445a9968216a61c385a5862a0da22d0cb410b430dac2d0cbad06dd167e4a2859f92760aea09acb31026b1b3409acbc50d9502e609a8b30815702e4055c0ab0571167613b859d849a15a22cdc2dd0b370b4c2cdc2df0b372cdc2cdcaa51611166655285999082166658a8b088b2b2ce42cac20106190ce619c8b3e8b0f2ccc2c3cb310b0f152c2c3cb4f0b0f1b242c3c1ab0f2915e65158579944a0afa2b8c9ad168515a651d856994820afa2b0c6970ac31a845a7454f9662153e261854f8576153e34e86cc88c31cd4230454b8c5e152e3198b4e8a932ccc2a4c63f0a8f287c3c94545920e151648585268a731bd429cc6f1061514ce5a18533935a14ce5f989b48a630824298c7ab060d149659785258c72149644085f28a3f0b5418545198712149a28bcb370a2f1af428bc785106514563b888388a27131c296450f9686143e47c850f92e226d2286c95d07db0fb459f4035965e00d65b08035806a2cba27fc4ff1ea1142e27f8f4e89fb13f47d9450989fe3d4a283c4ff1ea9141627e8fb48a072cc4280c6a30d9513fe7a584ff859e3d3227ecfad09fb0b447d744fb85ba09ea27acb3309eb138c27ac4e909eb0af427ac79509eb0b4404bc771012d135616e84d4892b12547b444f3892a3d9a276c4951ed5136624a8f6c887b) (q (ReplayFast.packedGroup 6 0x3c1c200400b9d26002a3bbce9100150bb674782ec8eeb3a3417642eb9d160baa3afce8905d50ba674382e885cf3a0c17343f99cba0fe23aece5b07f10fde72c83f68ea7395c1fb43cf9caa0f3a3a6ce53079d0f0e72883c285af393c1e1412d825a0b5a39fce4b05ad04b60968e4c8e7b38d43bd473b9c661dea39cce310efd1cd6717877e8e6738b43c0472b9c561e02393ce290f6d1c4e71387b68e231c443dc43bb9c461ee2096c12d07751c46712812d825a3822345ce0d025b04b46f74689825a37ca197cdc7065d0ee66e283b88d0f370c1dc43b59b820ed233dcdbf07690ece6dd83b2876319ec1d843af9b6e0ec2096c12d075d19ee6dc812d825a366a333cd9f025b04b46c046639b0a04b60968d6a8cc335bc096c12d1aad18e60968d5a87eb34dc1fa43f39a6a0fca1f8c63907e10c0e69883f0825b04b41814639825a34ca1e4cd110791142e68783c8878f34341e345099a160f1a1e2c50907890bfe68383c4825b0bfc09645099a120bfe17f8cea85ef0bfc677412785ee049a1dec3bd024d0bfe17f8cd08a0f335417fc2ff1971141617f8cbc858f0b1c31c44ff8f9618e220bd031082d13f6819841687572fe41d544f397f60eaa177c2ef0e210bc6178866085df0bbc38942f185e2198a276c4ed0e65136626c866689db13b439a44d989b219ea276c4ed0a09136626c84fc89db3e8439c44d99f3e1a1a24ac4950e750ffe1ff873c87fb0ff43cf43fb87f61e7224ac4ff09b10ffe1ff84ec87fb0ff424a43fb87f613ca27fc4ff1ec10ffe1ff8f5e87fb0ff47ae43fb87f63d6a27fc6890a0d0ffe1ff850887fb0ff427f43fb87f6142a344cf3d0e7d0ffe79d874c87fb3ce434443fb9e6e1e821fcc75f0e4d0fde3ba8752879f1ddc3ae43c38f4a1e8a16bc7b105ad0eee71087b2865f0cbc39543b987fe1e0a1dac3fd0f250ece1fd87c487630fe43e443af8d160ebe6da83f6860734bc1e7412d9a0a0f0a060c12d01810bfe17f83ba825b04b418142ff875e0ee2096c12d05fd0ebe1da83af98e60ebe1d983af986e0ec21d5c3af07570eac60743e387c622461f38b3e8db740bc36dd031082d197632e8b3489eb1b6c598437589ba13d2136ca0b06e90996132826c88af107422b447f88fe2d0a423c4e7108d20c630e88308c9718fc3254641859a1902310c63f0c4120ee32f8b348def187437b45bb841216ea340c811167100ce0198b4286cb241c1b2457781761a022bac5751691095612a8b34807315dc5a44035806a00e2054c003015101ee161807a89b7002426d42b385662cda156c2ad166d0aa61548b368f4f20ec59b42c985921e9a3ccc79916651e563ca8b328f2f1e5c599487b90f62ce2419c833166d20d641a8b3686df0dbc5a0488d8aea2d22366c6cd1661220e54f8b48907320e459b46c98d922cc243fc9b1168521e64db8b4290ef26cc5a1486f800a25aa38ac2cb0e2919a6001866890d70b444f24869859e24e2431c8c1167d1826160860885570aac59b45f5918e2cfa003c00713a50b162fa8b2e84a7094c59a4095858a0252184c30916710c361868b388afb15f45a44861860e2ce2185c30b167111d623a8b428f371e6c59946cb8d962cc2363c6c716611b3e3678b308bf717ec597409981322d0a09cc13916611fc63f88b34827704ec598436d86da2d02236c46d16850ede16683b686e70dcc5a0437186e22d0242ec9ad168500de01b8b2e806300c45974655858a195242dc8c5167d216645f8b3e909f22f459f47e9856e1fa2426cb37109b079c426c1e91071212e09582bc908f10642dc4137966204de212813690870e2c293483f91c22d0241ec0bd107b015c07f436b920e292a0cacb1f032b294456b417b82f606560ca876086d32d041b4c36b06d30da441ec38f065520de4f8883793da0afa418c0591063185c418c0ad165d2096067882581ae0ae2411c2cd1251207e59f881f87d20d861c4836180ae0d8240dc2d30ff32cdc55240cb81961fe607386008fef0b4c3fbcb37069d1fd65a487f38aaa15ea3f4c2970da91f864068b348fb72d0c3edc4190fb30e2c23642c7858e30ea3e5c2c718711a2e3458dde8f931a2c6f047c58d16378a3dcce371c751ede71b8e3c8f6738dc71c47b19cbe398a3d2ce5f1cc90b5e16b8e728f470b5c73a46898d123d123d0c6891e851e7e7b78f728f3b3dbc7b846878d0e3ea233dc67b1f79199e3338fc68cc7198c7fd46618cc24012332c66520351e4e3458de48f071a2c6f347819c6e38fa3bfce371c811dee71b8e428eef397c73347759cbe39a23afce5f1cd51d7616b8e768ea70b5c73c474d8d123d1a39fc6891e911cf67b78f748e773dbc7bb47398d0e3eaa39ac67b1f7d1cce3338fc88e571a2c6f4472785ae39ea38cc6652039006e00d8d608e27198c7fe47118cc2401a387c01b1ac5004e0098d7c8e1b1ecc386c7b50a4d1c2e3bb870b8eda0afa384c17d0e13061415e4707871611da382c0a70e0b0274082426d966e09b606b826d84da0abe08682ae8e070f9c381cbf10e0712e437a470182ca1c060b3870196861c065f787018b3e1ade5a186b796261ada063cb35018f031c21b457b8af62d221f3c95307cf0f9c5a146fb966a1bee19a86fb816e1bee12f81048def185c37bc61f0def2cbc37bc0b501fd1bd62ba8b488c432cc4310c0850c43) (ReplayFast.packedGroup 6 0x286c15f494b9672252e40d8adc928729ac441493b90362b721a6ceed069b0d34775493987b623c249bc88b109d171e33685c78cf20aea188cb4106232464188c3110b8f2e842e34935898a24d641a893583d61eda499c81b12672454499c91b06bd24c616f8931903624c61698931922a24c659b8931949e24c649489318d9224c648d893181760d7a494c69d125324a42fb492f92520aea122c249048924b67bc892d9ef624b6218892d886a0ae2495c881107d24a6070892994da2c1a493c05918690c465a0831186da0c462ee831186222462492c7430ec1248e5528adc924324f4490c9470bed247e49e88ea923b085448ec20f1065246e10a891b841e131248cc0d51233034c48cc32b1049245e59889178576245e2fb89178cda176248ac81b15b9244e5a18913929e180a27bc4f7122713bc15e4911820a24465b38106921f2ba443b490d839e1b32485c2d3166d24162fb8905966e241615d8905841e241634f85b492071a9c481c69f057524061d98df491fb3a8c47ec3171d4923e605e8b2e91ef092415d47b58f6a2cca47acb3111eb043409d477d84060c3a025c39d009709fc025c0110097012c5a647798efa1de63bc82be91e70e2c479c3910ae123c618883b686770cec59f48ef968623be070887691db2cc4476c63711db19c436348eb968623ae0708876867f0cfc475c09b067123a66cc88e98e16365a473cb3f11cf0e2419c48e581ee1342234cdeb08d3088c6f641ad9fae06b619b8fd4833f35a40cfc19f1acd03864b9846881bf038406fc0df057106960d281ac91c70b2c2b448e182920af246fc6c711bf094418948c78f32231e17a88c6822b33a408ac11519cd08ce11988df8576237e0dd88df837a1c520b1c27f02c7058c14145a58b4a2d020f2c1e511bf078441c48db8e36236e3978578848b06fc12248d9832e09ea46bcb3311af283446bc7710f2d01b6036815091ab129c46ac4af0579234e25c857491a33de4468c6391ef5233e7eb88cf8ad23f522a3c63b0a8d231615f88c58f76216e3b488388f6f0afc3dbc5790f6d1f2650f8ae28f6f29ac5844639930e23121e2c0a705050ec67eb83b1946e3f52163c3f1058f0b1c1d8c50907630fcc1d8cd5d07630f141d8c3030763361c1d8c66707630ecc1d8c7b707630fd41d8cd5f076335d41d8cd8d0763006c1d8c3c9076335ec1d8cd8f07630cbc1d8cda907631a1c1d8c7c9076318e41d8cda5076319ec1d8cdff076337ec1d8c3b110b7385c42dce1310b7383c42dc75d10b71ce442dc73310b71a2c42dc73d10b71d4c42dc74d10b70b5c42dc7cb10b71dd442dc75f10b70ba442dceb110b73abc42dcead10b73b2442dcec510b73b0442dcee310b73b7c42dcedb10b71e0c42dcefd10b73be442d48cd86461242465c31b0921232645288c991362d3a463c771057d23164c182ba887f03b415c4439887210fe21f8b4c91873b2c461cec711872264461cee311873b7c461cefb11873bdc42dc7810c571dfc315cf310c573cbc315c8a90c571e94315cf950f3918365a1860d872618aa0a5c14b057916a62ac857a83432cfc0d0c60d0343216c0d0c1a10b5123061f588c192ae2d2245fc545072f0e5c59f440188023caa39fced71de91c9e76b8eee8e233aa475e42e79d523b0a096c12d05cd1b5e39f82e68d17382c39343bb9c160eea1d7c3af1be10ec61d88df68d13360c6ce46679b06368a331cd591ad90c0e6ac8d7285ff0bfc181412d825a198638886618d1618e634483b1876218e633386398cc60fc61f8866089eb087c27a43f18c720f161f883c585ee0f1227fc6d716710b1e16388c0818313fc06048bd89fe22f2093c4ff024d22be27f88c0825b13fc096471189fe1c42345c4ff0d151a2627f8688876313fc1d8466789fe199a331c4ff0cc5198627f86608c7313fc31c43f189fe0fc21e2c4ff0789141627f85048a0f13fc28342f789fe0bda44bc4ff117d0ef627f83bc90bf217c53448959322225a35ac9910d691f3652288ae889b291444a4429889a10a2196c44d06590c0655d87cc824f049c18048c1824e33c245fc12711810ef61de88be917b0ef445e45058a0a33b2283c50719d903060608cec9183141467948bf8a0e33ca45ec0c119e50bde06082f68f431e8481347198e324092456c7a120490bbe7ef82ee8f3f3f7c3cf47b19fba1e7a276c4ed1fa51e763ce8fd2892b12543d847938f261ec2454c4951f0d22763c98f8680033c0400047839e021e0a44cceff0f05224e7678ee68f973b3477347779d9e3ba2005c00b1d651cf63bb8eb287f31cf41fc475d8e7a1d7239dc73b0eb91f267018e1a8f8b380470d47b99c063872285ce011c390cbe6d7832e8027004c6ca43c98026364a1dfc3bf07910c06180850a8f6f0efc28545058a0a334a060c0c119a5141e06085068f6740a481643ab98160eaa3d1cc0d075513ce60684f289b313647e843ff87fe1e8a3d8c3ff1f111e961ff8f8287fb0ff47bf47a387fa3e121fdc3fb1ef903060608cba824f030409345058182141238cd0130e311e8680887188ccb403c33242ef9fd60bba3cfcfe905dd0bc67f282f089db3e6c276479d9f3213b224acf3509291e4e799849480033c5c00047839e2a0002205cf1308151e06788840a880b3c3c202477f9e1a1012201cf0b08051dee78484028803)))) (q (q (ReplayFast.packedGroup 6 0x3ae4198c3311d6d2706086864c937b2ce44dec20910c11fb63f68ad6936f20f459f46fb8df626de59c89b782aa26de18589b78fce26822e8c1050ba303fc2e8c0590ba317444dbc4b9136f09c42df45d19436174638e85d18ec217463eb85d19036174616985d185be174642685d1907217462e8894c9343206c56e46fb96721bee0aa86fb8df60c2a4c9c4b91361264616b89919e5e264617489918efe264675689919df226467608eda8df72ce437dc37f0df7264c37dc9a10df7055437dc0b70df714fc37dc4d10df710dc37dc2090df71bec4c8c3e913232cfc4c8c3dd13230f4c4c8c723132326444dbc9bd136f25c44db49bf821a26524dec53f137b0a1c4dec9bb137b0b4c59b49bb816e26ee26889bb8e4626ee4d189b7816e26de21b89b782aa26de08989b792be26de21089a4934705544d1c0851347020c4d1c4ad13471e6c4d1cb2f134727b44d1c9811347268c3b049b58fd226d614c859a9367085441c4991841226465a089918b662646599899192e2264618989918a92264609f89919322188237dc1550df51c8e3918b3293632f6c3b0483f90fa20fa4d7cb37135f09644d7c2ab135f01944d7c1e3135b110438549a193422ce24d5c1750579269605c89a5971605022e8c2df0ba317444d2c76113471fa44d1c2990b35174625c85d18522174614785d18b7e17462e88b089343206c56e499b884205024cac13f132b2db409d49939672264e0aa886093230374324498f8572086610c8436931b0fa459f4985852e261614c8b0892970dfc4a5ca931295260630b898180b2260659f897787d203fa4a5cb39129705544a5c94b06151086207842188420ae24a5c94b1671257e40d895d85be246a4a5c81b15b924ee082893b81fe24ee12f893b80b224ee12c893b8e461d8236fc84d0dbd0dfe5a4837f86fe24ee4078b3492673bb4499c3511dd5132e412810486ff2d241bfc37f09972ce4265cb330997132c499c30b1267059c499c9531267259c499c35f12670594499c20f126708544af46a78e6e1a9e3a082be89f7209427d4429904a10a613f84298abe0ae21bfcb3906ff132c1bfc94b06ff2d241bfcb3306ff2b741bfc30b06ff254c1bfcaa506ff059c1bfc16506ff2cdc1bfc96706ff083c1bfc5b506ff03741bfc80f06ff09641bfc43706ff04bc1bfc09306fd109e353897686ff109c1bfc42906fd132e59c84cb85ba132a0a2c339028b051415e44cb9692132e59c84cb899624ce59a893394a224ce1698933966e24ce5528adc8a9b101c15c442988521532495cb41125723fc49544cb9672132e4a584cb8fee132e49d84cb9692132e4ae84cb94a6132e52884cb949e132e56484cb9672132e4c084cb9686132e08984cb9672132e16984cb966e132e59984cb8b66132e49984cb9682132e2fb84cb8826132e20384ca8227084c089498185a6260659b898185be2606494898192662cca4aec915167124ee49d895d9672257640d8ada92772cc449dc0b712772ce449dc15512772d2449dcb331277287c49dcb4112772db449dc13f1277257449d497b86ce25ee00481a4924f249c619462b85ce18ae770862b9dfa18ae3c0862b8e2218ae76e862b9df218aa4acc9591691247e5a1891f8b8e247e33c891e92ef047c4bbc69f12ef0b3c15d4187830e25de0c1897792ca0c4a1c8ca1f0723288c1c8cb4107230e4425044bb897614621c7cb2f071f18dc1c7c5c7071f1b241c7c5df071f07141c7c2bb012b221c411405d871e017602e809480ff01fc4bbc081169925d67bc897592fe3dea1b8c71f06e323e41d6416d82da0dc2244caa5091125c6042831292df05945a1496b826a2cba4b4c4df0579257e59b895f9662257e5a1895f92c6257e552895f869e257e490896092972d244a5c94b12bf2ce44afcb3312bf257c4b4c95312d30c2c4b4c16712d305944b4ca8f12c525864b086ca92cf2cc44b3c0bb12cf02f44b3c6c712cb18dc59749639662258e5a1896390ee258e5288963966a258e527896388b2258e475896392e6258e2678963920a258e36689638176258e0de896386be258e1078963966e258e5528963869e25863c6883292bf2ce44afcb4912bf252c4afcb3312bf25844af47c3812e1f0e3e1883892c329fc4b0c81b12c30b7c4b0c2dd12c32c1c4b0c7f712c30b744b0c2d312c32cdc4b0c2df12c3206c4b0ca5112c32cd44b0ca4f12c3287c4b0cb4112c324cc4b0c92912c317dc4b0cb4312c3261c4b0c38b12c305941a5493385be24ce1698933903624ce4998961906a258605d8961816e25863c686c892bf2ce44afcb4912bf29444afcb3512bf2cc44afc15512bf02dc4afc13b12bb29444aecb3512bb02dc4aec35f12bb0a744aecb3712bb011c4aec15512bb293c4aeca5312bb29fc4aec81b12bb0b7c4aec2dd12bb1bec4aec91b12bb2c1c4aec6ab12bb045c4aec0e112bb12645a1495781c22c1a4a5cb491297203c4a5cb331297252c4abcb3512af254c4abcb3912af0c2c4abc16512af2b744abcad712af288c4abc48512af059c4ab495b823e16d24abcb4312af2d244abcaa312af255c4adc87712b72ba44accbdf1105255e5a089579662255e49e8957928e255e4a78957920a255e59f8957826a255e36589578712255e5978957810a1692487ca87121d254e59c895382aa0df24a6ca0b129b) (ReplayFast.packedGroup 6 0x12d40cac88d032b1aa40cac19508932cbc224cb350893207c224c44911bd23e659888f98c6e23e633b86c682d305a447045d59662175659f85d587d217560b285d582ce175650f85d5942a175651185d59682175625a85d5940217561c485d5965e175629385d58a5e175638f85d58c6e175609a85d58412175617c85d58f36175636385d58cf2175633685d591d617562ea88f9911a23e648f88f9952223e61258adc8bab19dc2eacb350bab19e42eac66d0bab124c2eac53d0bab14ec2eac6050bab248c2eac24b0bab2cdc2eac91f0bab109c2eac5bf0bab0ab42eac1490bab076c2eac1e3057908ae42e822b843e08ae11585f68a3312d428c45d18616174659c85d18fee174637d85d1966217461bf85d18ba217561f285d59686175659c85d585be175659985d59416175650d85d58baa23e659a88f993ce23e616988f9903623e648a88f9966e23e646288f994b623e614988f992e623e63ea88f98bee13122eac6fb0bab0dfc2eacb390bab2cc42eac2df0bab175447cc9bd11f122a67eb88a991c63f523b1cecb0ec73b8c3b1cefb0ec71e043b1c7830ec73cc43b1c8a90ec7230c3b1c79d0ec73ab43b1cf950ec70ba43b1c7a50ec70b5c3b1cf2f0ec71c4c3b1c77f0ec7383c3b1cef70ec737d43b1cedf0ec70ecc3b1cec50ec736843b1ceb90ec73adc3b1c8a711d1116e50d845b929a116e22d87638ec62d3a47ccb3311f3286c47cca0b11f30b4c47cc81b11f3245447ccb3711f3181447cc37111f3270447cc9b511f312e447cc9ed11f327dc47cc57d11f3231447cc4ad11f3098447cc63711f323e421b49b5966626d640d89b58c0a26d61b889b5936a275e59789d7817a275e3b089d78fce275e02c89d793b2041a4e0c81b13830b4c4ed49b585a626d659b89b5966626d630b89b58c6e26d63b089b58f3626d64da84ac8ba32ce42e8c5d10fed234e25c88d393ee1bd22e8c5d50ba30dfc2e8cb390ba31bec2e8c8d30ba32cbc2e8c5c10ba317444e0cb35138324544e0c2711383124c4e0ca510af517462ea85d1966617461bf85d19672174637d85d191a6174659785d18b8217464de85d1817a17424d0cb4313433e2c4eb49319e5224c61cc8f268ba324542e8c9d90ba329442e848d39672234e59988d39436234e4de88d39662234e30b88d38e3e234e31b88d38f36234e49888d393fe234e25c88d39342234e3b088d38926234e4f388d38fd2234a498c61712632ce4498c931138312e44e04931967224c63b089318fd224c64f38931903624c648a89318c0a234a2eacb390bab0c2c2eac7f70bab2ce42eac37f0bab24c42eac30b0bab2cfc2eac3e90bab2ccc2eac9bd0bab16cc2eaca150bab282c2eaca230bab286c2eacb410bab0e1c2eac4b50bab28042eac52f0bab2cbc2eac71f0bab27fc2eac5d51383206c4e0c915138318144e0ca8d0de917562ea89c185be270659f89c187d22702019c0330201270616989c19036270630289c1938215fa498c37f12632cfc498c3e912632ccc498c9bd12631bec498cb31126324c4501c6a914072cbc501c83d14072cd4501c71d14071524501cb4114032cfc500c4b5103d24c65a1893186fe24c659f893187d224c659c8931966624c637d8931966224c62d98931942a24c65118931968224c61858931896a24c61c48931903e24c62978931965e24c62ea89318c6e24c649889fe91c7238c19b4931966224c640d893192622806302888c93ff1bb44ffc88d13ff124c4d0454d882615324e8c9d1168527f675c89fd974a3ada4fdcea313f70c9475249f98bee1b224f7c05913df185c4f7c8f901fd279e59c89e585ba0c2a4f1c2d30615278667489e18d4a339a480c2d712033684480c9010e25277e6b489df92f6359a4eecdeb13bb08546f649019202383a469c81b11a70b7c469c63d11a7166c469ca810af5111e3b084479536234a222cf79088b3dec222c447088b111415c499389a2264e44689938e46264a4edc6df13b721344edc59b13b70a6415f49d99036276612f89d98c0a10da4ebc9751185275665a89d581b232da4e9ceed13a72eac77549d192fa2746371887e939b0e5416446fb939a1bea4e7cb39139f080c43049cd967227360aa89cd840621824e5cb351397060c268492b968224ae31d892a93473a8c4d1c88b1d49266e5a1899b81c2266e2cf8878930b3bb44c2ceeb130b0d4c4c2c347169925de030897692972f843f846fb86fe1bee4a586fb8df6261659c898582aa26164c2899b8616266e40d8ada930b2ce44c2c155130b2ccc4c2c9bd130b2cd44c2c71d130b16cc4c2ca0b130b286c4c2cb41130b0c2c4c2c9cb130b0f944c2c3d3130b0fa44c2c3dd130b2d0c4c2cb3f130b206c4c2c2d3130b0b7c4c2c2dd130b23144c2c9ed130b0a4c4c2c99b130b02d44c2cb2f130b185c4c2c9850ec1266e169899b966e266e40d899b9666266e38e899b82aa266e4d0899b9346266e52d899a85270a4c58248c5918a2cda4e5cb331397286c4e5ca0b13972cd44e5c71d139705544e5c9a1139729744e5cac9139722344e5c57b139712e44e5c2d313970b7c4e5c2dd13810a4e1498b06939320944e3c55904fd27166b489c586ce359a08bc1170271270613889c18c7a270608089c18dbe270602c876093370b7c4cdc0e11337000c4cdc9c11335270e4d284c48663)) (q (ReplayFast.packedGroup 6 0x22d4122c8b70ec106be59881af968606be5f781af90ee06be4b981af849206be59781af93f606be4ee81af9afe06be68081af824e06be69681af87ea06be38781af9af206be6c781af9b3206be6d481af8d0e06be6fe81af9aaa06be6af81af9aea06be6c581af9b4a06be33d81af9bf206be70c81af879206be19781af8f7206be39a81af87f206be39e81af8c5e06be4be81af92ea06be7ac81af921206be47d81af873206be49881af9f9606be7f081af9f1606be27e81afa03e06be70381af9c2606be39581af87ee06be3ba81af9d6206be0dd81af95ba06be30281af89ea06be4b181af89a206be21b81afa01606be0c581af830206be10a81af841e06be0d681af966e06be72281af907206be4f081af90a606be3a681af95fe06be45781af8a9606be32981af835e09163af82458f66091628482458c1e091676482459d5e0916456824587e609163b082458eee09163d882459aba091645d82459ae2091676882459b0e1d8a0ddcaeb03772a940ddcaef03772cdc0ddc2c90377083c0ddc4970377152c0ddc2b1037716d40ddc18b037706040ddc2c10377183c0ddc01f03772d340ddc761037713dc0ddc4b90a5d06d650d81b5941606d61ca81b58a9606d639b81b58e822532092cb31024b1b2c092c4cf024b2414092c923024b0b34092cb37024b083c092c5b5024b04940dac9c9023d04b659c812d86fe04b6599812d8df604b62e8812d832a04b6115812d861a04b6104812d942a04b66d8812d926204b6511812d9f9604b650d812d941604b64e2812d9fc204b650f812d9e0a04b65a0812d966204b60b2812d968604b67c5812d82ce04b6696812d924e04b66bf812d9a0204b627e812d9cfe04b6667812da03e04b642e812d90fe04b610f812d87de04b64a7812d928a04b6124812d9eae04b6805812d965e04b64fd812d903e04b63c6812d8c5e04b63c8812d8c6604b66cc812d9aaa04b609681b5966a06d670281b5936a06d624981b58e0606d637a81b58fea06d628881b5896a06d64ba81b593a206d635b81b58e0206d63d981b59faa06d676881b5898606d62a781b5915a06d62fc81b59c8e06d63d881b5848a06d60e281b58d3e06d665b81b589e606d667381b5858e06d675c81b58ca606d645981b5872a1d82096c6fb025b2cc4096cb39025b1744096c165025b2d0c096cb33025b059c096c967025b0dfc096c85d025b0fbc096cf57025b21fc096c21f025b0924096c195025b2514096c22b025b3e2c096cd2d025b249c096cccf025b17bc096c9d1025b1adc096c701025b275c096c12d036b130c0dac9050bf104b63c8812d9aaa04b6598812d8c6604b6317812d8f1a04b650f812d968204b6597812d93f604b64a7812da01604b64a2812d967204b6186812d841204b650a812d9b6204b6498812d944604b67e5812d9fc204b6782812d943604b6505812d9afe04b609681b588c206d63c881b58f1a06d650581b5966206d648281b58bf206d627a81b5837606d60de81b595d206d657581b595de06d638a81b5859206d641b81b5929a06d62a581b5914a21aa096cd01025b049c096c3f5025b1c3c096c9c5025b35e4096cd8f025b3664096cda9025b1a1c096cd5f025b35d4096cd8b025b3694096c67b025b37fc096ce07025b385c096c3c9025b0cbc096c7b9025b25d4096cb39025b0c34096c209025b2cc4096c4fd025b39fc096d01f025b387c096c9dd025b2414096c735025b37e4096cce9025b17e4096c3f9025b384c096c8af025b06d4096c1bb025b1cf4096c72b025b1424096ccb7025b13cc096c3f7025b0fcc096c661025b04b4315c7750c573574315ceb10c5735c4315cd870c573684315c3b30c5737d4315ce0f0c571c4c315c3cf0c570f0c315c75f0c570ba4315ceaf0c573ab4315cecb0c573b1c315c7770c573b94315c7830c5713d4315caeb0c572bbc315caf10c573f5c315c7b30c5722b4315c7b10c5718ac321c9cd0ca513d630284f5923a10da115cb3904570594115cb430457059c115c64304572cd4115c22b09eb2fbc27ac87709eb0b4c27ac91509eb2cdc27aca5b09eb25b427ac9730a9d08ae598822b89ea08ae3c6822b85a608ae40d822b85be08ae48a822b966e08ae11588348c872ce4321c1650c872d0c321c1670c87276c321cbef0c8721dc321cb390c8725b4321c9730c87190c501c7e71229190e59c864385be190e4b386438c86280e21b8a03940628161698b3694072a94501c92314070a84501c2151407133c4ffc78d1071190e59c86438926245222dca0b08b7286c22dc46108b726c422dc79b08b7183c22dc8b108b721ac22d41af9dda06be4c281af835e190a4edc16513b72d0c4edc16713b721744edc94513b7253c4edc3ef13b7087c4edc96713b71adc4edc9db13ff27fc501c54f121527fe2bd89ff84c210da4edc4931229275e36389d7836e1b2a124cb31049318dc124c13504931b1c124c2490b8d26d659889b5966a26d656e89b5848e26d62cf89b5898626d62fc89b5839e237e5ec87f0903f1b1c40fc6cb103f06dc40fc2490b3d175609e85d58a56175625789aa832b1bec0cacb39032b17440cac165032b2d0c0cac167032b0dfc0cacb33032b17540cacad7032b124c0cac7f7032911263548b30832b2ce40cac30d032b08240cacb31032b2cfc0cac3e9032b) (q (ReplayFast.packedGroup 6 0xab638b82ad84ee0ab613782ad816e0ab63fe82ad86f60ab615689ab828226ae20789ab884226ae41289ab84262636082898d8aca09fa0a0c085028305044c6c10d131b2cdc55242ad96660ab625682ad8f360ab659b82ad8e160ab608682ac92d3294c4b4cadd12d32a9c4b4c8130df525960428965817225962d2896492c716cc5a0493b969224ee25c893b93da24ee4c6888c83cf079c3cd49279692249e05b89279026249e407892786fa249e16f892785ba249e535892792b2249e58489278a1a249e14b893a818b0314268489792f609ea1dec3bd112f009c44b48db807e09fa018c315006122fe1888910891b123445fc81110c122ee5a188bb87c61fba459c7ef1685207e09e881f935614aa3f7c41b0fb11cde23085268d6f20d435bc1cf107107460e281d183a2131227ac4f5166d19765a4865d8e0a19761e985be89eb025c41c44e987161b42246c6b7091b2184246c871091b1234274c65d09d32d24274c53709d32ccc274c4e909eb285427acb4909eb12dc27ac6f509eb13d4293471b94361c6e256871b8e362532355c9a5106919764098860894302141b6448d90c21236438848d8d6e123605b848d9666123650a848d94461236187848d891a12865a484a1896e128629384a189ea128608284a184e216fa246c30f091b2ccc246ca1f091b2d04246ca15091b288c246c861091b2194246c871091b1adc246c0b7091b202c246c737091b05f4246c185091b1234250c81b09432b74250ca53094329fc250ca8f09431974250c6ab09430cdc250c38b09411ee60a482808d572d0c355c8770d5725cc355cac90d57294c355ca4f0d570d7c355c83b0d5723ac355c91b0d572cdc355c5f70d571aac4ca473789a61cde40d8adc8d6f1adc39bcb490e6f2ccc39bc30f0e6f218439bca1b0e6f287c39bc73716811d9e50d86988e6f1eac39bc0b70e6f202439bc37b0e6f0b4c39bc9d90e6f206c39bcb370e6f244439bc6050e6f26ec59f470f8c0e16e2380c2150e031f7c21b46b79026218234fc42516811a6616f869994162702321c38b0c872cfc321c94f168518ae04289a48bf328ac2fcc8db0959174618b8b3e8b2b10442cac423104913f622b8b3e89eb0f9427ac3ef08c1124e2ab828088c32d0c230c8bf10b9116e0c0845b8422094a217cb33085f1e54217cbd70f2d0dfe4028b4885932d0c164c8fb059325e443c42c78f0e0b1e04b82c78ede0b1e3b282c78ec20b1e3a08b4e832b18dc0cac729062504960ca8125824a0b1e59c82c78fee10ba0cac125032b2ce40cac37f032b080c0cacb33032b273c0caca1f032b28540caca23032b059c0cac165032b2d040cac30d032b2d0c0cac4bb032b12dc0cacb3f032b15140cac85d032b0fbc0cac94f032b22340cac4931229049637d8125967204962e8812582ce04960b28125832a049609282c796660b1e16382c98592116e59a845b861a116e104845b9662116e5a1845b95ae116e52d845b94b2116e38e845b825a116e56d845b848e116e2f7845b869e116e4be845b92e6116e070845b899e116e261845b8c66116e366845b837e116e0e2845b8d3e116e156845b8f32116e3b3845b8e16116e2c3845b8c1e116e3a0845b914a1822164c6fb05932ce4164c5d10593059c164c37f05930654164c12505932ccc164c16505932d0c164cad70593124c164c96705930b1c164c12d05932b6c164c24705930d3c164c97305932cdc164c20f05930b2422dca5b086d0b2659882c9841e0b2648282c9886e0b263f785f8858f1fdc59c422b8a5208ae295822b894e25a2096cb43025b21fc096cbef10ed04960ca81258df6049659c81258ba204960b2812582ce04961bf8125966604961158125861a04961048125825a049609282c7966a0b1e38e82c796620b1e5a182c797de0b1e43b82c791f60b1e50582c792da0b1e4be82c792e60b1e26182c78bf20b1e36382c78f1a0b1e0da82c7858e0b2652d82c98faa0b2607082c9838a0b2638a82c9906e0b264a682c98ec20b2630782c991620b262a582c9947e0b2643582c995ea0b22163cb35058f2d0c163cbef058f21dc163c96d058f25cc163c4c3058f25f4163c71d058f23ec163cadd058f1fc4163caeb058f2bbc163c1cf058f0b24163c8eb058f152c163c823058f183c163c8b50ec106ee10b81af83020962092c6fb024b2ce4092c5d1024b0594092cb43024b2ccc092c167024b259c092c195024b04b4092cbef024b21dc092c909024b23ec092c37f024b08ac092c30d024b0824092c595024b0584092c14f024b25b4092c97d024b25cc092c125035f282c0d7ca1b035f1fec0d7c461035f2cc40d7c249035f2cbc0d7ca15035f0e640d7ca23035f06bc0ddc78d03771e440ddc1bb058f1814163c437058f2e64163c20f058f1a6459b41af941606be3fd81af899e06be56e81af924606be57481af95d606be59b81af841e06be24b81af856206be39181af8f3606be22d81af8eda20da092cb31024b2d0c092cbef024b21dc092c973024b25f4092c96d024b259c092c8fb024b2ce4092c30d024b0824092ca15024b36c4092c595024b286c092ca0b024b2714092ca1f024b3c14092cb41024b288c092c927024b39fc092ce1f024b04940d7c78d035f1e440d7c1b5035f06bc163c4c3058f17e4163c905058f296c163c823058f) (ReplayFast.packedGroup 6 0x9644d0c05f050123de23e852682a301ac0a848c38a06230e59888c38b8e1b1a45ecb43117b1b2c45ec9d711ed172e02b85ca8ec7204c59c4745817a0422391caa5160d19863a286618e46268230fc7230c3f1d1446143ff8e8a0ffe391876287f71d141ff43f18e8a0fea031c61f00c7018c330432f8c3e0cbe03183f08027004c19740c180c60302283c06311791416031850487eb018c28342f780c60bda1dec06307790c0e30f8302824f049c1fa48af80c622ba3c9c7450f2512563a2849489db1c8c27646638c3e198a3cec7230f39136639184d8913b1d1444e47a58e8a1e921fec74507f9276e30f8d5c93b3187c6af401b803635ea062c0c51669186630c89d98e3a2cd24e9c41d15ad14fe29f89d38ab6274e540862c93a3221c2fb45d58baa149a1f5c3eb1121273e3d58b32939b2cc44e6c10d139b26544e6cb41139b287c495449d893a2d0a4e4ca53139314fc5a448f790ba23de10f88f790fe23de4a388f691c305c447049c3979227ba4dec4b50de926ee40889bb902626ee40489bb8af626ee05b89bb866a26ee1348104936b08243cc485790ae26d6420830893672cc44d9c5f70d9904ee05b813a935f080c4d5c38b0791268e3b789a38eca2d3a4c6c083131b109405c469f810a1a7e31d869f8d3e02e24c0c825020524de59f89378c2e24da0a8c17502a125a659a89698a6e095a4b1cb3712c720d44b1cbe31065001e44280069197150446549279672249e0aa8860919712c446548fd8ef623f6201885b8fde1c9a22ac06505790f2625b8526877f10741dfc425077f11545a1432995562b6a009c01b00270f24009cd7f0027004c194cd6706532e4c6b4412780c6049e09383299a060ca6680832986520efa3f7cf030fdf274c78247459eae1d163a287ef967e1fbe7ac87ef8fde216e4608b428fdf3d5c3f7c3e31eb11d167ab874587ce3d62391cfcd0e4711f47e5401b8036187e6a9861f8e463552031cc3500c7018c30fcb3f0c3f187c6194063986a018e0318c32802735e400943bf915e0efa34cc8fd0d33268c59f44978f5626f2246c3e90b7d079e50581e7929a079e22181e689130f74244c53d0fe90a3e5a1828f87ca1fba0a0c6170be5045e5d4857c81bf084c4b440c7996a031e06f8cb681630504058c49701631234058c20301632ccc058c48901631d14058cb4901631864058c14101630824058c81101632f24058c80d01630df4058c2df01630b74058c2d301632cdc058ca1b0163287c058c69901632d04058c7610163111c058c4b9016315f4058c09d016318f4058c26101630a3c058c4370163031c058c097016312b4058c0b1022f20d408bc085022f0ae408bc421022f1afc08b4745902e0502156c2ad16811bee0c0825a8c331c7c30cc61907590c76751831d863a3a9218dc31b0923062c24844898282122624486fb96921bee29b86fb8a7e1bee24b8adc89d705cc15e414b8302052a157c2af166d125e408849790360df2244c81702810fbe11e8238855b020c2d24141816e05064b1814182820ab615683ef87de12265538489959a122609284899012122621b8488881f0fa444643ef96920fbe1bd83ef87de103e212840f8842103e56e840f8fce044a1f7c48d07df080c1f7cb3307df13ac1f7c20707df08041f7c20907df282c1f7ca1b07df287c1f7c40f07df25341f7c93b07df2d241f7c37107df02dc1f7c49707df254c1f7c86507df1ff41f7c80907df10dc1f7c91b07df26941f7c08307df2cbc1f7c98107df1d841f7c74507df0a641f7c29b07df0a5c1f7cb0907df1fd41f7c55507df13541f7c3ef0df70fa437dc3dd0df715f437dc9190df7218c37dcb3f0df7148437dc88b06e5125e24684979666125e05b84978406125e104849785be125e16984978ece125e3b0849780b2125e4c08497820e125e597849793b2125e04184978fae270a207cb33081f02dc207c40f092f254c24bc865092f202424bc437092f085424bc20f092f216c59b42ad891a0ab659982ad82820ab610182ad84120ab2207c277081f0b7c207c2d3081f2cdc207c8c5081f1da4207c9b3086d0ab61b882ad816e0ab640982ad901e0ab65ef82ad86fa0ab621b82ad8ece0ab612f82ad8ec20ab602c81068283258c0a0c48d02832ccc0a0c2ad0283286c0a042418e4609062de82588473090411cc239092d05065a481418a6e05063028141954e050637d814185f6050629d81418a7a050605b81418ffa05064048141892e050611c81418282103e2078927904a26320a0c0b702832d240a0c8090283125c0a0c72302830dec0a0c20902830504493c9270f35125e24b89ab966e2a92493cb49124f0dec493c809124f2a9c493c0b7124f2ccc493c927154925a6067827e924f2cdc493c10d124f083c4d7462b83b62cda156c2ad0c57294c315c48d0c572ccc315c2030c570824315ca0b0c572534315c45d0c5718ac493c537124f2b34493462b94a618ae56e862b954e18ae40986fa855b258c156c48d055b0824156c2ad0c5714dc315cb490c571094315cb330c571c5c315c2770c5709bc315cacd0c5702dc315cb330c57204c315c37d0c570b7c315c2d30c572cdc315c0970c5712b4315c62b10690ab624682ad84120ab64b482ad96920ab630282ad954e0ab637d82ad85f60ab655382ad96920ab629e82ad9666))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac629e86b187aa1ac62098641864219022ebcce90baf339c2ebc9e10baf047c59b4551857a154625385518aa215f2274c8e909d3078c22044a599d212962528ce689230bc4226cf91074313647ed40d1996a03460688cb683d70fcc4ed4109895e042629d832280772c4c01dcb430077059401dc03b021321cc185409382aa024e0b386ca80a71f0c59b403b943e00ee5a0803b962600ee5a1803b871600ee525803b8076014e54c805387ca014e0b280538da2014e049805381ca014e1478053880e014e02981098b7e04260508109949204260578109966204261698109904a04261308109966e04260828109821207ae34881eb901a07ae34681eb91da07ae36681eb84b207ae59781eb8d4a07ae00e80a880a7287c029cb4100a72c4c029cb4300a70e2c029ca4b00a70f94029c16500a70394029c5d700a71b44029c40700a70a3c029c09300a700ec029ca1500a7287c029ca0b00a7286c029ca2300a7292c029c3e500a70594029c4b500a72cfc029c9c300a712e4029cb4100a726bc029c2df00a72b14029c2d900a70b4c029c82500a72cdc029c1eb00a71a44029c68d00a723b4029c6c700a72cbc029c79100a71e3c029c76100a71b7c02941eb966207ae08281eb8b8207ae05d81eb815e07ae59781eb857207ae38f81eb8c6e07ae16781eb8be607ae4e886c88077285401dca1f0077282c01dca1b0077288c01dca4b00772b1401dcb4100772cd401dcbd90077203401dc03b03d712e40f5c4b703d712d40f5c4af03d72cfc0f5c1eb07430e84226c2df089b0b74226c2d3089b2314226cb37089b2c4c226cb43089b0e2c226c3e5089b0594226c6d1089b0394226c28f089b101c226cb31089b2094226c105089b1704226c101089b02ec226cb2f089b0164226c637089b17cc226c6c9089b221c226c5f7089b29d4226c987089b2c04226c8e3089b1b7c226c52b089b08243b043a5904a09fa1d0c87307430c2c1d0c16507432d0c58941eb949607ae50f81eb968207ae1ee81eb81262c4a01ac05f0069024e5a180938716024e20986d08077292c01dca990077287c01dcb41007700ec049c3dd01272234049c09303d72c4c0f5c4e9168500ee50a803b943e00ee505803b943600ee511803b959e00ee525803b807607ae59a81eb8ff607ae40681eb97b207ae54c81eb968207ae0f583a18b7e0e861f283a196862c4a0f5c55903d72c4c0f5cb4303d726bc0f5c38b03d70f940f5c16503d7149c0f5c6d103d70a3c0f5c20903d7101c0f5cb3103d720940f5c2b903d704040f5c10503d717040f5c05903d702ec0f5c03d03d72cbc0f5c76103d71fc40f5c63703d70d9c0f5c79b03d71b240f5c28303d7209c485403b966a00ee3fd803b901a00ee5ec803b953200ee5a0803b8eb600ee3ab803b892200ee2df803b8ab200ee589803b968600ee1c5803b82ca00ee368803b851e00ee203803b882600ee598803b904a00ee15c803b820a00ee2e0803b800600ee05d803b807607ae01e81eb965e07ae3f881eb8c6e07ae47c81eb8f3607ae36481eb8be607ae0e981eb83d60e860d583a1904e0e8641b83a187420e963e783a58fa20e9622683a58d6a0e961d286b184361ac2248c3e509232d0c589432386461242434c38b16852136257884d8a7615f23a2c84f0e8b24dc2f2c325165d123644f8868887312d424643959b320e563b98d9685873cc4161c49505871e9451c4231914e3ae2037c5c1165d014e59880539436014e5058053872a014e4268053929a014e41280538532014e3a080538536014e3a280539602014e029806f809a01be4c1806f931601be21a806f931201be4c3806f887201be15c806f8a9601be161806f800601be5a7806f8bca01be15d806f8dce01be431806f84621b1a01ac06f0069297e33a82ba94972d245874433949610ce5a18433949210ce24c84329497292c5a14033968600ce02c80338c2e00ce59f803387c200ce01980fe8f871f0c15f48a7914e3ada52ec93d14bb251c15d4a53929e294e0b28b429497101c525c42d069529265a18a498572292624c8a49882611b2504cb4314132d04504c0cb14110e9659f83a596820e9618b83a4818b2cd4062c183018927e659889f98b8e27e24fdc15501611a664fd86998d322cba522c0b3057128e67ca879c946f1bc41844957954a255a51acb35146b1ca451ac6770fe127a61f389e9929e16fa4a1c59d118911a659b8469966a11a63de84698d6e11a626284698f1611a60db87f0879327a44a1432d96860cb6378885c864f37ac193cded064f11a4193c7bf166d078e6cc81e39b2e064e3b9819383c62cda0c7c203079100be445802f805e063e193818f831e064e19681928d4f2cdc353c7610d4f0e54353c2c70d4f1e6c353c8330d4f069c353c6a7169d28ce2538a338aae15f2359c2930d671acc5824a0d91fe283228ac2df0a2b206c28ac2d30a2b231428ac515166d28c625b888c945f3e54517c79f145f3e4426c4a2d9fc228b626b87b091473ae4451c8a31d6d28a64628a298fd228a614c8b00834b06946b34a2785a60c3a512ca1f168110ce21980e49443112c3104a198d3a286635185e494272724509c53715ad28362738b409413101c1a54a078176281e3398436940b272c5974a038c7e2cca4eec4e513bb12bc29347eb8fd609624d0c2111343) (ReplayFast.packedGroup 6 0x1f3c224407f89ce01fe103807f80e601fe12f807f848201fe21b807f8a8601fe412807f923201fe002807f86da01fe300807f92e201fe05882c680a31064028c3e100a3014403fc3db00ff2d1c03fc83d00ff259403fc47700ff22fc03fc82500ff2cbc03fc42b00ff01fc4614b47902e24425a2c8ff168b2cfc5a2c81712212cf653f8b3d95962c1a541c813169129ee5a48a7b902629ee5a48a7b933e29ee4d38a7b82ca29ee1858a7b85be29ee53d8a839506256253dc99914f7269c53dca7b167b2b2c583472390a21c8a59dc9a91677259c5994b2d823e04d2595cb4316572c7c43c429185222cae14c8760964b241c59f416d82da17720b3c16716650f6e2a183da88bf021422fc63708bf117c05c4b21966a2c8605e89ca962f3b0458bc77f162f3b8477b4afd89722bf6546888c95f32cc457cc0b50171278e4f18b3887db0f9c1f64aed964e2b5a574c56515d309c40824901966e24067228901872a2402573c39916612b9629b8ae5901e2d22570c3890b4923be5a188ef963223ba563c283158f2e7413e4a03807e16d249bc3e110791a4e5018b40856b0c4c15ac2b50f351436158850d8b6a14360a8850d8146178a077c6930a19028e07780a3814624da2a2ca0d0a890e1e1c3846c958b015407f4ac182ce2b0638e8258957f19dc55fc055165d1ee60a887b8957b2c9c56d49d193a22cfa3fcc20f0ff1143628681048a8f2ccc2a3c71f0a8d0e6631f86c6872f0e641cb4abb96922aee25f85be9573285456f4ab7842e096a21fc0a1087d2ad65a18ab59646180e3018b42826702140994ab396862ace42e8ab3941a1cda099c1330d8d2abe2258aaf883a1b1a0bcc2b302f305e42da4aad85622ab607d82b2953f3b4c54fc9fd1da127664ec8b36952f242c59f4a85966e2a161398a85955213d2522cb37148b1664522c987148b290404b486782b2219e4338a4585be0c2a4eec58713bb183c50046c5966e1b1655586c493b32a944ecc841098923d65a488f5879616a20bfc8f502ff05fc4ecca85166d27260648a4493832ccc4e0ca210625154e2a9857a8e0b1c144e0c3d30af523c647889c18186270605789c1904a270624c810091e303fc478c10711e3033c24c479f81e20db21edc3db0f3f030c3cfc41f11e11cc659b8731812e1cc62fb87318f4e1cc65f58832884f109c398c2d305651a7e31b869e89b3080c4304449812e10ba056c0ad07a10ffe32b83fe871f1ed422442c7871e2cc2098c78b058d00be098802e85df1364177472d89b21e7a00dc01b1b211bce00d8d8e824f049c4ec418d8446063610787f082cf1cc40b3cb2f02cf06340b3c72d166905660ac81679662059e379816782ce2ce248fc66d123d17e62fc8b328e371c6c599461585be2702019c615006526864d08b3484572774115469f8d3e2cc20f3c1e71665243e572890e8343068459748c7918e2cca228c451166921364268b488a3f147c59c470193921c024c6c98d166124ee4f5893a9197138c465445b88b62cd20ddc1bb16690176102805c93df18744f74967816e259a1c8ca15072106560ca8b328a8f151c5994a31818628c2084c4e5021125c63da8970932b26545984a958b1216e2548c55905712a2e2ab82bc828f017c0a3c14705792a1e5538ae0950b2a942624a2391fe266a4edcedb13b73b744edca231da526462048991882a20923f9cb490fe70f943f948a78aaa2a021f9c8af07e714241f9c3f3114f276c453ce1f114f2754453c72b114f0304453c74d114f0bfc453c75f114f0c0c453c8a713233abc4c8cda113233b144c8c3b313233b7c4c8cdf513233bf44c8ce0f13231e044c8c713132326441614a8194a22a06247857a94ef2cbc53bc67714e3185c2924a699d8a29a67608a699dbe29a676d8a699dfa24c232bc6990caf195c5a0428b851629a614485f28e1b02ec386c0b70fa1082629382098e1a08223dac7b50413082459c4a659662299637586c6891f27242474a6387fa3e5a530c03b166519463b086518c361942525caa715b9121e5a08487883e121a51ccdeb147308546f649bf966226fa1d2c20f074928c61ee8a318a7a0eda511ced1144727f438849319df224c62058931931624c24e8c86313a32fb442c48db808e236a498ca2d126324c44e8cf2f0585270e50f8ada8d5b06dc35647098e12095a087c10f025126f620589bd858626f6797898b8efe262e202898b8fde3bca4c4c1db09d110d621a89898862262631c898980060ae24c3cb37130f2a9441c46238c462cc21f5cb4907d70fac4464881969222061f2888c89032d04240c8810901260e5188b48926f00fc15c4935968624d61c9893587c211b221cc439169121d6104887590ea2182485cb4912170fa44de48a79b0e229e6c488a79afe229e0cf86628f6f2c5c3db4887926a2c5a3e8cb310fa31bc436347cf810a1f3e04187cf86261f3e3978b2e8f870164080409d911a027604e857c8eb700ec058434581aa0d1606b8345819e0d16069834596820d162108345868a1d6e041875b8b5a209209dcb310277055409d475787121d5e25a852e892b226424acefb092b1e0424acf31092b3bdc24ac77f092b3cbc24ac4950eaf3bcc3abc77b0eaf3cb43abc3fb0eaf13b43abcf950d6b3e5c35acf8b0d6b10f41fe44a581960ae2063c8af018f141c063c4a5018d)) (q (ReplayFast.packedGroup 6 0x35da57cc01b1b552b961938df895070c9c6fe4a7b863a3aba53bc31d1d6128e603a8f2e944301d479849fd824e35d2455ceb9115722ac75b49999dbe266676089999dfa266208bc1170af51abe67486af822a1aba36ec87f0dbb087c36ec2470575019603286dd80ce0ac230fc0af0db90b0e03a82c39d960b0e76382c39dca0b0e77d82c38f020b0e00082c38586187e30f89fd9e5e27f654f8b1681df056407749bd850626f602f82bc8147028c15e49a9841e0cd21e2c3c50501269e5a189a79f16269e4ba88a4933f32d44cfcb85196d06960d28d6893333b6c452c075114923f639f88fc92cb23a459948a59df226f2379ca150de72c8c56d469996661a662568699979a1e62094cbb70bc5011617b8045818201161d5804599d2011667380458bae0116022812982522cc232bc0970caf22944d140138036004e6d880128037049c00dc01b0caf35d432bc6f30c87067c6bf4327864e190e51c8b34863b195c18ecb3f063b1a6418ec31d16810e3623e838d89760e3632188f687070e0c1c6c38d1699049e09386279a5a189e0ac8d2a863b189c18ec31d165d22fe16785f691174084445c97511171994445c3fd09211fb650587ed95522b6a3e7cb2f0f9f1c9453b47158e2a1b6a357c6af166d1cbe765872f9dc61cbe772872f9da21cbe4fe8ec4889b1e94226c3fd089b3e5422647158cca408224ecb43093b254424e4071817601c22f2c88b0bc90aae23d82aa8ce71374339c4e3057910b631b83998e5e0c4a091c399166104860918121824210b63d9842d915a10b60d687b080eb3ca403ac3971e4d00b60168075966a01d640480758ce601d64d3807582ca01d603a842d95c610b640d830a80eb00b403acb3500eb202403ac42d00eb266403ac9a700eb059403ac30b00eb278c03ac2df00eb206c03acb3300eb0a4c03aca0b00eb286c462401988ee0066300801980ea006648c80198c9e006619080188ce710b4339c02d0ce72cd4339c9990ce7269c339c1650ce72944339cb490ce70f94339c8090ce72a04339c55b0ce70c2c286c2df0a1b206c583444982ca112604284498c7e112631d84498896112657c8b2e885b00b4216cb35085b0594216c80913cd0b1e47f8b3e80a3071438a402d805a014602882c796920b1e0b282c785ba0b1e409837c8473096c11ccae504b1058e2038163885a11da028c02d00a30b74028c05102c7269c0b1c1630473123c11cc53715ad058e0b281638616058e016816390261fca051c181165d01460168051967601464d3805180a2028e24780a38a6e028e051816395ba058e55381638a6e058e3fe816390060492051c55501470b74051c537014714ec051c53d0147123c051cadd01472a9c051c23901472a94051c2810147143413f405188fa014602880a3814603561cb818e80a3014406ac16501ab00b406ac5e901ab204c3f940a3942a2cca028c3e500a300b4028c051014715542bf4051896a014659f805182ca01461f2805193de014625c8051966601463da8051805a01464d3805186e201463b080518ece0146185805190261fca016c999005b269c016c051005b058c016c02d01472c1c051c6050147156c051ca890c5900b6552802c80e319cc268402d954e00b60168071959a01c602880718a6e01c616380718f6a01c659d807182ca01c603880a3908e2d02038c53700e32704038c3ad166500b659b802d954e00b6163802d934e00b6028802d87ca00b659d802d82ca00b6224802d95ae00b62d9802d968200b6169802d861600b6404802d902200b6082802d81fe00b6107802d81aa00b6069802d805a01c62da8071856201c621b8071803e01c603880a38a7a028e5a680a3904a028e05187cf87061f3e06e84768a7f059c29fc7ed09a1112624784498fce11263fc8436858f0b1c224cb3708930594224c2d3061d10ae4238b40858f2a94163c051058f269c163c999058f058c163c2c7085714dc215cb070857156c215ca890c590b1e55282c795ba0b1e29f8b0682c70b7c0b1c16502c72194185407f9dda01fe775807f926601fe1a3807f86a601fe15e807f8c9e058a028c05100ff266403fc9a700ff059403fc07f058f0c2c163c2df058f206c163cb07058f2454163ca7f169101fe4098b4880a32d24028c16500a3014403fc81313c501465a48051933201464d3805182ca014659b805194f6014654180518616014616f8051967a01465998051969201464d38051933e0146441805194da014624580518f6a01460b280518616014659d805193520146028807f968201fe47f807f944201fe5a2807f967e01fe40b807f84be01fe1f0807f907a01fe120807f965e01fe22489c080a3269c028c99f00a3220c028c48b00a31ed4028c16500a30c2c028cb4900a32cec028c05100ff288403fcb4500ff237403fc25f00ff0904189405188320146535805194da01460b280518616014616d80518916014603980518f6a014659d8051933e01464d38051935201461cb8051901e014640b8051840e0146273805180a201fe59f807f80fe0b1e08282c7820e0b1e1e682c7858e10ae05c842b8bba10ae1b6842b88561f3e59787cf8d3e1f3e35484498162230a215c04d085700ac21542c7810a0b1e16384499186112659784498052112602684498c0210ae1958644858f0214163c0b1058f) (q (ReplayFast.packedGroup 6 0x26f62ab89bc8f8b123c56b479d90262d22018c031165d1e4e247879389721e4e546857c84cb155413244018f4a1006474840194c61e721f8c40107e113b63c984ec8f3b1f1427644038f261e721dcc403162d006e00d83b894732be41dc467b803619ea510caf90cf5049e0938d8c93fb27f46c64687824e362a181c9fd1b150bfe17f83028817102c5104405880a28e2176c2ed14ed0ee61dc8a828cf71a1c54143b5876a2b921e3c67b15c907ae1e381ea8d4f1a9c5994ab396ee2cc24e9c6031565014e50d8052805f00bc59f487582b221d23c1c783166918963128b3485d7255417542c787ca0b1a09bc637026d1ee620e89d28a1b0b74286411b82361ee25c4c80916712e064098b38950b279459c424f849e2a1226cc4d9167112262448b488dfb056437e415397022ce202ec15300b92de65bc8b38822f045c5a44afd891e2bf25b4c4d91671232e0c588ca8227044c59a43a9891e0ea24ccc499099509961328b36931723f43bd4949967e2526769894986622662414ce0f1053361c414493f927e25264a482ba8da7071436947819ef21e0621a8f7a89e313c415e472f9dc61cbe3978ed28eff2cd43bfc5ff0669124677b84918efe124651c84919df612463c084919442124626b84919fc2124247ec78114411dd63ba8a76914b3b6c452450592660b0a249cb4309272544249c6eb1569065e0cb849389260af2226c98b089b23f422640159b4200565b4801483e725f40f9c97903e72d3c0f9c1f303e90fd65b08688804f1414013c02707e9299e5c48a76938f035c4e3498d901e2cd244ac89514cd1fbe05a898c8f0705f43c1c21704b102564a2809480031e0c000c0010fdf1fbc77d4495968212567828494802f005c3274b8d966e2e360888b8d83be0aca09bc085026f18ec09bc13716812e2e3fe8b38936f2bbc43f48299b422d123bdc2e70ef70c743bdcee10ef73be43bdcef30ef7262c3bdc77b089b28e4226cb17089902060b380818d3e0c4a02ec08100b90f261e48b48876736c41d9cb330767199c1d9466197ce21ea1f6c79907db20a43f842eb87da0bae4a789b685d3083c174c21305d33914174c32705d30ae4174c74d05d30bac174c2e90cc30d343304015966e005672280158ef2005616b801497131d4c3ba4b6996d21c4a5c2caa115b52e0e7f087b097032f7443d4b3b96ee2cee2428b409447288c5a14a7b80ee2e024d4c9a9166904ee06d813b81f604ea331c54109a10b1e5a182c787da0b1e1f482c7858e21e22c9c2ff0b270ba42c9c6630b272cec2c9c6890b273b1c53d42e387b62cfa132cb3504cb083c132c2e304cb26a4132c27f04cb0a04132c0df04cb14f4132c2650b27164c214403180ae00c25c0c3d309952dfe5528ae296fb24fc4754b7b82b20c2a543cb39150f0494543c9fb150d2de65e9887a96ef0dec4df45098a1207aa029ca0b00a72b2402945f58bea2dde5e18858892b0d341614491892a12467798491945a12463bd8491915a124658b84918db612461fd8491a04212464ba849096eb08545bac5ff130d06de0db8b75837a1e9a5b9cb4116e7287c4954a7b94f62d52342c85f0d090d561aa864e89230ff4248c4910cc92dc60b3879a93b7276c3314b69968a383a53dcb690dad198659d866194f6198253cc0e114f12cf677e89a6960b076c15e459d96861676070812c87670ecc2cecb3d0b3b383c2ce4abd943e2af2581c3bf16e129e65828a79960629e65518a7994f20aea5b8c41d10f12dbe070812c96db0f4c5b6c3dd02192dae2968b6b88fa2bb2563c213158d2da61d783ba96cf07ac5b3c50916cf0f1c5b3cd0316cf278406046998d322cca5b2c77f14712d8617f866296bf2d245afc4b71101130619084c0879f0f3c3af40158d1200561748015875e005659d80158776005676380158dae005234cc0970d312d4e5998b538f6a2d4e5a989b496bb408436d49579626255a517c7a5145f0ff45174b5b85d22d6e59d8b5b9d8e2d525accb530f312d5e59e8b579b620eca00acee516a9003e597800f89e6003e3d1800f801e005600a8b4c96ab0b9c5aacee116ab0c74452cefd114b000445244919f2a12425a9cbcd0f352d4625a8b4891d31dec58b459d9fc21676389859d85ae1676174859d96761676760859d9db6167677c859d93161676452859d8816167651c859d8f621676510859d8f4a16767eb859d9faa16767ca859d8b3a23a639688e991d22d467c88b518d122d461fe8b51875e2d4658b8b5187762d4647e8b518dae1c425a5c74d16971d7c1ff4b478e9a1d7e3af8a7a8ef336643bcc7791b2d043e674810f821e339a5a2c3b3167922763a6889d85ae22763af889d85d2227653d889c93b7030417f49d393a6276e5fb8ad8931336644c4c9891b2d24061748b3a913b2cec16146af8d5e339a313c689075d16de5558ad887e72ccc1f9c7af0b6d0c9e1938900863b0c744ed41eb8c4e07aa03ac32700eb189c03ac31d00eb01d41f9449580ea1252330c0750cc10ffe19383ff80ea0ffa031c32700c7189c031432f8c4e0cba200c07508010bfe31382fe80170c740054711863a1c423c9c0750f250b9e18e82e68f8b01d444e473d863a1cf21d7c327075d004e00987c5864e1f12285c3270a17004c2854b3d864e37d259dc31d1d592c5e03a8f2c8037006c6d44127824e) (ReplayFast.packedGroup 6 0xaae59a82ab809e0956552860484670d3c02741a1929206820cbc2610af9053659c814d82aa053608a814d967205361018860822b065c08ac14d022b0454119c04f04672ccc119ca15069d0666291857c832f2cd40cbcb39032f065c0ccc1550161065e027834e82d306b40b4c2bd02d314143d8415b87d2056e25a888c829b1ff40a6cb35029b2ce40a6c14d02b70554058414d90060536092814d954e2b6a088ceed02230d6c775410d8de221ea085c7110e7d013e027810b8216043650a8b3282172cd4085cb370217083c085c3350217123c56b404f966a013e05b804e813f2d2404fc559013f027c2df404f966e013e088804f8216013e027810d97022d22085c155144d013e027810b966e042e161810b9666042e59a810b9076042e247810b8222042e27f810b890a042e5a0810b8c4a042e0c2810b82fa042e107810b896e042e29e810b96d6042e56e810b95ae042e085810d954e0436132810d871a04362df810d829204362ac810d857a043608682aa82172cd4085c83b021714f4085c4b7021713fc085cb330217123c085cad7021711f4085c8f7021726ac085c39702171184085c32d0217056459d404f8d02013e161804f809e042e59b810b8222042e27f810b9076042e312810b8216053640a8b4882172cdc085cb350217289c085c14d0217056c085c2d3021713fc085c48f02170614085c17d0217083c085c4b7021714f4085c19702172dac085c10b02d313bc0b4cb8d033104461618111966e04460e4862482170dec140404f809e042e5a4810b966a042e59b810b8216044640084208217201c5a4404f9666013e22a804f966e013e161804f809e042e0b4810b9672042e3d5825480bb2cd402ec18500bb14ec228404f9666013e0b4804f809e017659c805d8de20176422805d8f5621ea027c977009f2cfc027c169009f08cc027cb35009f1e0c027c4b7009f119c027c9cb009f1144027cb2f009f0614027cb73009f11bc027c05d009f2654027c111009f042c027cb6d009f069c027c04f01fd119e59a8467891e119e29e8b3a84671ed4119c23304ab2ce412ac1590cc108ce59c8233966608ce3da8233896e08ce5f3823392ee08ce59f8233967208ce59a823390f608ce40082338de208ce32e8233846609564e58255911a0956597825587ba2732119c48f046714f4119c485046726fc5a04169966a05a625b816982aa05a64fd816992ee05a659f816982d208ce4a7823394260faa0b4cb3502d3080c0b4c15502d308cc0b4c30f02d321840b4c9fb02d3119c0b4cb2f02d313c40b4cb3302d32cd40b4c86102d3119c0b4cb2f02d30b940b4c78302d312dc0b4c92b02d3284c0b4caed02d311bc0b4c25502d311440b4c53f02d30a740b4c18502d326540b4c33702d318dc0b4c16909f329e427cc66d09f31b4c2ef4169949e05a6479816996be05a60b4857c89e32cd4278c6f109e3284c278c25509e32ccc278c29d09e32654495445588aa13c63ff8b3888ab1ffc22a4467966a119e50989ca88ab2cdc22ac2c308ab080c27f4421824a1086543842192a6108614f835e88071014201c40308433e54210c3fb077323a41dcc85b07710dee59b837b8ab20dea0b4c73702d305a429442c38586108659c8421966e1086169895286f7155c1bdc10d06f705e41bdc45505650b0e3fe8114855f0e5c157c46710b90996460889084670b5418741eb872e07ae1c98b2a83cb00b44dc411597ba04520d3c4f7034f2d340d3c4f909e1045659a8115816e04520d0c2b90343111424a417f954a05fe420817f966605fe7ea817f919e05fe454817f948a05fe521817f8ed205fe0f2817f846605fe3e3817f895e05fe084817f906a05fe3cd817f92ae05fe446817f834e05fe117817f87d205fe0d08b4e822b07ac08ac11502ff2cd40bfc17f04cb02c41a7417f83d605fe3ce817f822a05fe132817f891e05fe59a817f902205fe1bd817f966605fe0bf82af96820abe55e8aa484cb07ac132cb3504cb1e74132c11504cb2044132c37b04cb2ccc132c48504cb2d04132c26502ff044c0bfc42102ff2cd40bfc43702ff08540bfc84102ff21ec0bfc9bb02ff1bc40bfc3dd02fd099659a82658f3a099608a8265954a18120f5c11503d705640f5c15503d7054c420412f87ba04be29e857a822b2cd408ac79d022b2ccc08acb37022b083c08ac437022b123c08ac53d022b121408acb41022b0454097c811025f0dec097cab3025f1bc4097cad7025f2b74097c0b1025f2a9c097c153025f0b9415741159666045659a81158f3a045659b8115841e045621b8115891e045624281159e0a04565a081158a7a045612c8115825e045608a81eb915e07ae70f81eb9c0e07ae00981eb9c8e07ae39d81eb9b6207ae6bf81eb9fc207ae80f81eb882e07ae0ac81eb82ae07ae7c581eb902207ae66781eb93aa07ae0aa81eb84ca07ae06081eb9cfa07ae3b181eb82a607ae3d981eb83d60b0e39e82c3a0160b0e17282c392ea0b0e45682c38d0e0b0e51082c39c2e0b0e39a82c38ea60b0e3ba82c38f8a0b0e50d82c393120b0e4ef82c391520b0e6d282c39ae20b0e3d882c3878e0b0e6c382c39c260b0e6d082c38e560b0e5a282c38e9a0b0e70782c38ebe0b0e38982c39d960b0e16b82c38eee0b0e48082c3892a0b0e16189bd874a26f641289bd9266)))) (q (q (ReplayFast.packedGroup 6 0x14dc023c4d1008f0724023c437008f15f4023c0470103098418640479022011a02ec4e11529011e59a8047809e011e04d80479692011e29b804788a2011e0b380479666011e05b80478d36011e21b804780ba011e0628047965e011e05c80478102011e0aa804781f6011e25b804787d6011e2be8047813a011e446804787d2011e1ee8047967e011e22b8047855a011e18980478c76011e09b80479682011e02381858992061207dcb3901f72cd407dc04f01f7026c07dcb4901f714dc07dc45101f7059c07dcb3301f7031407dcb2f01f702e407dca1501f712dc07dc88d01f70c4c07dc13701f72db407dcb3701f7210443d4081966a02060278081813602065a480818a6e02065998081816e020634d808180ba02060628081965e020605c808192ee020659f808181f6020625b808187d602062be8081911a020622b808181020ab623e82ad8b720ab647082ad855e14ba07dc09b01f72d2407dcb3501f702dc07dc04f01f714dc07dc0c501f72cbc07dcb3301f7285404040b98d2202e659980b982b202e659a80b9809e02e604d80b9969202e629b80b9816e02e61b880b9886e02e616180b98a6202e605c80fb967203ee07d82ad96820ab615682e993f60c4a07dc15901f72cd407dc09b01f72d2407dc0b901f70df407dc04f01f7218407dcb3901f72ccc07dc53701f702dc07dc37101f7109407dc4e7034102e659a80b9809e02e604d80b9969202e629b80b9816e02e659980b982b202e616180b9886e02e637880b9817203ee04280fb8a6203ee1b880fb81f60ba65a082e9943e0c4a07dcb3501f714dc07dc0b701f7056407dc43701f7265407dc04701f7061407dc0fb05d30ae4174c3dd137502e605c82e9827e0ba620882e988461922161c7051691026e40b809a855b1884156c423055b18fc156c085055b1884156c13f055b104432442ab8cbe2cd212ac71f04ab18ec189423393ca2ce204dcbdf0135075e0188b4083432cd40d0c437034308540d0c2df034316e40d0caa703430a7c0d0c0b1034313140d0c9711349056e33287a081372cd404dc0b70137056c04dc04f0137204c04dcb390137249c04dc9530137055404dc7b501370b4c04dcb3301372cdc04dc9fb013708cc04dcb410137026c0d0c1a103af192c0ebcb2f03af0c4c0ebc2eb03af059c0ebc37103af1c840ebc4ab03af123c0ebc95903af29ac0ebc0970f2d026e599809b966a026e027809b9672026e0aa809b816e026e208809b883a026e211809b8b2a026e083809b9222026e082809b80b2026e59f809b84ca026e4e8809b88ae026e1df809b9606026e164809b909e026e0eb809b92da026e4b9809b90fa026e511809b8006026e15c809b8136095612a82ab8b620dc212acb3304ab0c4c12ac76104ab18d412ac63f04ab068c12ac29b04ab1bf412ac3a704ab1f3437f4233966a08ce4098233967208ce4fd823392a608ce0278233924e08ce3da823382aa08ce05b8233884a08ce0d08233965e08ce0418233934a08ce12a823385d608ce120823284ab257c59a4233809e08ce2128233966a08ce4098233967208ce0aa8233816e08ce49382338f6a08ce4a9823393f608ce0d08233965e08ce0418233934a08ce59982338c4608ce273823385be08ce1008233840e08ce18982338c4208ce3618233829a08ce2ee8233868a08ce1568233864a08ce083823380b208ce0158233909e08ce32c8233895608ce12c8233805a08ce247823392b208ce487891a83432ccc0d0c71f0343117c1894185884a061627385b881030204268417f9da605fe765817f9dc605fe000817f9d8e05fe22281a082b71d8c0adcb3302b72cd40adc15502b702c40adc0b702b7013c0adc15b02ff059c0bfc18302ff2cbc0bfc69f02ff14c4189415b8ec6056e59a815b82aa056e058815b816e056e269815b8efa056e40d8ae2829b0e5c0a6c38b0a6504560678ac6821f0b9c18e404f829a013e409804e821b195c086c89b012d013e08a804f9692013e25b804f9666013e08a804f966a013e5a4804f821e013e2be804f8ab6013e119804f88fa013e086804f82b6013e296804f809e05fe0a6817f943605fe2aa817f8b3205fe471817f948205fe0c2817f812e05fe12b817f841e2dd20adca151665043e59a810f9692043e0278254821b2ccc086cb49021b0aac086c3eb021b15f4086c09d021b2234086c881021b0f74086c555021b08cc086c115021b080c086ce7d021b381c086c04f021b0e54086ca15021b36c4086c67b021b385c086c013021b2cd4086c14d021b1ed4086cb49021b2104086c87b021b0564086ca1f021b2d04086c10d021f2de4087c0b7021f26fc087ce45021f1d74087c73d021f340c087c10f02b722bc0adc50902b73e2c0adc15b02ff3b440bfcb3f02ff333c0bfc6f902ff1b940bfc55b02ff3f840bfcf0502ff286c0bfca0b02ff402c0bfd01f02ff105c0bfc7b302ff16640bfcaa502ff25d40bfc8ad02ff1b7c0bfcb0702ff35a40bfc99702ff25cc0bfc97902ff25b40bfcd7102ff2b740bfc17f0587049c161c7b105873694161c3c70587384c161c73905871d4c161c7750587224c161c55705872754161c0c105872d84161cd8905873684161cb450587383c161c73305871d34161c75f05871ff4161ce1f05870ffc161c2e9058724cc38442ab9692) (q (ReplayFast.packedGroup 6 0xdec22fcb3108bf14f422fc56308bf09fc22fc8db08bf117c25fc9c7097f0e9425fc11f097f03cc25fc407097f04d425fc601165d127658a892282eb064c4d6411b82ea046e08d82bc88df2ccc237ca1f08df18fc3cb4467966e119e2fb84678576119e555883488c3267c060445f86f6117e598845f82b2117e378845f9686117e1c5847e88af1dcc315445597ce21ea228cecb0e5d111638e8445966a0dc221fc413168110ee59c843b8dc210ee424887a881f2d24207c4bf081d04f609e843b89d614aa211c88f104510863de866886b30e5c1acc9070a4d0d561ac835481ff016407fc68f01fd107631e841d9476250a20bc21d0df5100e46c840383362a2a1fac9db0d110efe6d083bf96c236221d3cb5916650e36309838d8c620e364848654831f2d240c7c4b7031f21c40c7c18f071b013c446438183022ada02dcb3f00b7016c1c0c31511cd0df63148b2e86f72024023435b8e260d6e345835b9c3e0d6e1d7835b897a0fd20c4c18906b7139446643458cfe025219ac3810c9d0cb602c88f0863b123c18eca5111190abe02b8364844717d459f41a184462cda023cb35008f02dc02341578af6055e21f8472808f0684023cb49008f011c0abcb4302af0f940abc1a102af055c157cb39055f0abc18ec437063b011c18ecb43063b057418ec37d063b09842bd42af966a0abe05b82af83420abe5a482af808e0abe5a182af87ca0abe157831d966a0c760d0831d82ae0c7659c831d808e0c765a1831d82ba0c76599831d8eb60c761be831d90c20c763da831d88da0c76459831d8a420c765a0831d8b7e0c76310831d84c20c765608312855f2cd4157c157055f2ce4157c047055f2d0c157c15d055f2ccc157c75b055f123c3dc4143911a050e0a1857a82af2c540abc04702af2d0c0abc157055f0abc18e4325915a0ba218ec1a1063b2d2418ec047063b2d0c18ecb35063b0f944dd42af808e0abe5a182af82ae0abe59982af966a0abe0d082af96920abe29b82af891e0abe02382af851e0abe2428b4083432cd40d0c0b70343011c0d0cb430343204c0d0cb39034305740d0cb33034314c40d0c2af03430c940d0caa70343204c0d0cb3303430cb40d0c04703432d0c0d0cb39034305740d0c41d03432cd40d0c335034318640d0c5e103430df40d0c31d034326940d0c1a1068b2b4c4b84335808e0cd65a1833596720cd60ae8335966a0cd61be833592ba10da196c2af065b168c192c047064b2d0c192c813064b2ce4192c15d064b2ccc192c531064b011c192cb43064b0abc192c41d064b2cd4192c325065b16e4196c813065b2ce4196c15d065b2ccc196c61906390c96023832596860c96409832596720c960ae832593c60c962478325961e0c9659a8325808e0c965a1832582ba0c9659b832581622dfa18ec47d063b139c18ec9c116810486090841685d31ecc20b42af902e0abe02382af96860abe59a82af82ae0abe59982af90260abe59c82af8eb60abe58782af824a0abe5538ada855b0f5c21a4049809200da0e4cef9011d06166d28a38827735c409340fb87a6154a062c551169102e61f4883c81372aac56c408f8e7e100a040cd990103365c040c1e31609011e0238b12809f09941574047966a011e05b80478102011e59a8047809e011e04d80479692011e29b80478d36011e023808f894e19ca023c0c5008f2cd4023c04f008f026c023cb49008f14dc023c69b008f10dc023c4d1008f04ec023cb33008f1864023c081008f12e4023c047011f02e4047c5b9011f03ec047c117011f15ec047cb3f011f0994047c61d011f2354047c177011f1624047c213011f10ec047c49d011f2d04047c185011f1d14047c397011f1804047c08f039300bc597418584ca0616157837281f7031407dcb3501f7013c07dc09b01f72d2407dc53701f71a0407dc43701f7204407dc26101f705541be40c5966a031602780c5813603165a480c58a6e031606280fb93522cda062cb35018b013c062c09b018b2d24062c537018b1a6c062c081018b031407dc4dd11a9031604080c5813603165a480c581f603161ee80c5966a031602780c58a6e031634d80c5886e031609d80c58b72031646a80c58b12031207dcb3501f7013c07dc09b01f72d2407dc53701f702e407dc57b01f72cd407dc53701f703ec21b413b966a04ee027813b813604ee5a4813b8a6e04ee040813b817204ee208813b884604ee09d81858af6061605b8185826e10da09dc26502772ea427e413784262a4207dc26901f7041407dc15501f72ce407dc84102a5031659a80c5818a03ee10982b8818b2d24062c3d3018b15642bd4081966a020605b8081966a02060278081813602065a480818a6e020621b8081966602062be808184c2020604080c58f6a03163d5830c81032cd4040c04f0103026c040cb49010314dc040c4370103083c040cb3301030204062c69b018b15f4062c557018b19cc062c5b9018b0984062c213018b0854062c619018b2234062c09d018b02e4062cb35018b0f74062c953018b1dfc062c2b9018b2764062c87b018b04ec062c9fb018b1afc1894081966a02060278081813602065a480818a6e020621b8081813a020620880818846020610982b8808f026c023cb49008f12dc023cb35008f02dc023c759008f2cd4023c04f008f026c023cb49008f) (ReplayFast.packedGroup 6 0x1ae15c806b880e01ae079806b8c0225aa02fc48f15ad008e24780238a6e08d2006c537001b123c006cb33001b08d4006c1c3001b14dc006c153001b17fc006c2e5001b2114006c00d00470a04011c84100472cdc011c53d00472ccc011c3a500472ab4011c06b004714ec011c1510047031c011c02300bf123c02fc48500bf2d0402fc38b00bf1d8c02fc3e500bf16fc02fc22b00bf235402fc51b00bf117c0bc400d9666003629b800d8386003618b800d82a60036063800d804600366bf800d9cfa0036247800d890a00365a0800d9e0a0036408800d971200361c5800c804726dc302400d90820036723800d908a003670f800d9b62003629b800d86f60036680800d8a7a0036598800d8ab200362eb800d915e0036284800d8d0e00362ab800d8a76003659b800d96660036040800d9b4a00361e3800d9c0e0036709800d8e5600363a6800d8ebe00364ea800d999e0036060800d85fe00366c3800d9b4200365a2800d9c1e0036389800d85ae0036480800d9d8e0036510800d9c2e003639a800d8ea600363ba800d8a16003639d800d8e7a0036765800d8eee0036228800d800200363d5800d8bfe0036172800d891e003611a800d9c0e00362b3800da01600362ac800d8aae00362b1800d8aca003659b800d9c3e003629b800da03e003629e800d8a7600367f0800d82de003615c800d904a003630f800d85060036081800d820a003612c800d801a008e011805f80be046615e811982f2046626f81198232047608e8193834e14ba0b7cb3702df2ccc0b7c08102df36c40b7c2e902df22b40b7ce4702df022c0b7caad02df0d340b7c1a502df3bec0b7cb6102df1a240b7c3af02df0eec0b7c6d702df043c0b7c2e702df3b840b7c4010325031e18b80c78386031e29b80c786f6031e59880c782a6031e42080c79c8e031e59b80c7908a031e70f80c78bfe031e17280c79afe031e17480c79cfa031e68080c7a03e031e29e80c78a76031e24780c7818e05be2b3816f8aae05be2ac816fa01605be2eb816f915a05be457816f8a1205be343816f82de076e04581db955a076e59981db9b62076e24281db8f56076e04081db9442076e5a081db9e0a076e40881db9712076e6d281db8a16076e1a681db834a076e66781db9c0e076e1e381db8e76076e6b881db93aa076e06081db9c2e076e70981db8e7a076e6c381db96c2076e39a81db8e56076e6d081db8d12076e3a981db8e9a076e5a281db875e076e3ba81db8ebe076e70781db8d16076e1dd81db9d96076e22881db85ae076e36b81db8eee076e00081db9df6076e48081db821e076e17381db9d8e076e77081db8802076e11a81db9fc2064e09081938f62064e15e81939152064e0ed81938e42064e50d879882df070c0b7c53702df054c0b7c84502df15640b7c55702df158c0b7c39702df21040b7c5ff02df0b940b7c53d02df14ec0b7c48f02df0ae40b7cb3302df1eac0b7cb8902df033c0b7c61f02df0a0c0b7cac102df09640b7c05f02df0af40b7c46f02df0ac40b7c15102df064c0b7c16f09c314bc270ca150f3111be553846f91c211be0b5846f957214ba063cbdd018f0c5c063c1c3018f14dc063c37b018f2cc4063c153018f17fc063c2e5018f2114063c281018f2104063ce47018f2cdc063ce1f018f35fc063ce7d018f3404063c53d018f14ec063c48f018f2044063cb89018f1d8c063cccf018f381c063d00b018f2754063c0df018f271c063c3a5018f031c237c01308df175c237caad08df1424237c73b08df0304237c15108df1a1c237c73d08df0bfc237cfd508df361c237cda708df28e4237ce1708df1cd4237c75308df1dd4237cb3308df36c4237c48508df0f1c237cb4108df3c14237ce1308df0d34237c72b08df1d34237c75f08df3b2c237c77708df0694237cb6108df199c237cb4508df383c237c71308df1384237c2d708df0ebc237c90108df0eec237c6d708dd13864ea84e186f6138659884e1938e13862eb84e18182138668084e196c2138659984e1966e138624784e18d1213864c484e194362b5a0d2cb33034b35a40d2c9df034b0694270c74709c3286c270c1930f3111be763846f88a211be77d846f800211be29b846fa03e11be174846f915a11be29e846f821e11be173846f9dc211be23784e188022e0a237ca471425100677b840196ca10062058401934e10067798401925a100218bc1c3062f054c18bcaf30c09070e1bd81c39662070e37881c39686070e37481c387ca070e0ac81c38a7a070e27081c38716070e0e18317820a0c5e067847e83870dec0e1cb31038705640e1c4e103871bc40e1cb4303870f940e1c53d03870c5c0e1c8250387070c30f431796860c5e203846e83870dec0e1cb3103871ba40e1c0bd03872ccc0e1cb2f03871c7c0e1c15903871bc40e1cb4303870f940e1c7c3038704040e1c31703872cdc0e1c49703872e2c0e1c20f038715640e1c27d03872e040e1c1c309df14dc277c37b09df2cc4277c6f109df2d0c277c3e509df123c277c5bf09df09b456b44e18a6e138624784e1968213862428b3288df1f645a1439987322cca162c2c5167d0c5e29b8317891e248a162c2c5062f17ec18bc31708df016419c41e188de07860f0854889932cc4264c2210993089c264c66b136512fe5008b2e88bf2d0422fc38b08bf))) (q (ReplayFast.packedGroup 6 0x64e25a8193902622320bcc8130fe5054659f815182a205e606e8179801a05e60bc81938336064e59981939012064e598819382ce064e34d8193886e064e10a81938bfe064e0d2819389ba064e2dc8193954e064e2c58193966e064e26281938d8a064e34e81938b3e064e0c981bb968206ee4e785488327064c0ddc3e5037705e40ddcb3103771bc40ddcb1503771c1c0ddcbdd037725fc0ddc1e510f5069600681a581ba069608e81a580d60af20cdcb3103371bc40cdc9671665064e4048193801a064e0bc81939662064e3788193962a064e0b2819397ba064e4b3819390f6064e2ff843682f32024023415182a205e61bd8b3082a32f740a8c15102f305640bcc3e502f303740bcc16702f305e40c9c549168105e61c5846c82a303740a8c16702a315240a8cb4102a305440b8c38b02df0f943684151962a054600681519666054643d81518bfe0546404815192ce10da08ec12b023b204c440411b8262046e30789a2823310b459940dd81ba046600681199012134206ecb3301bb02dc06ecb3101bb02f406ecb2f01bb18dc06ec0bb01bb0f9406ec00d01bb2f7406ec81301bb1c7c06ec6a901bb220406ec8f501bb11f406ec4b501bb187c06ecb3f01bb185c06ec52501bb17cc06ecb4101bb179406ec38b01bb101c06ec5dd01bb0dcc06ec0e701bb1f4406e4101896e220206ec36301bb0d7423a40c790f6031e0ac810080d70034035c55700d7204c316405f82ce017e05d87ea80b71c7c02dcac100b702cc597404b965e012e05e8ac0801b003458a401f8a022cc2006c537001b0dec006cb31001b123c006c00d003f016c00fc06b003f007c025c3050097017c025cad700971814025c47d0097012c063c737018f23dc063c397018f21fc063c21f018f091c063c0c701bb04d406ec6cd01bb1b2c06ecb2f01bb02ec06ec4c301bb08b406ecb3301bb1b7406ec78d01bb06f406ec0dd023306ec08ccb37023321043d340dd801a037600f80dd860a037629b80dd80b6037602f80dd9686037624780dd86f6037602580dd96d6037603580dd95ae037623e80dd8e6e037606380dd826a037659780dd9666037624280dd9682037630280dd940203764f480dd829203762ad80dd954e037617e80dd8a76037628980dd866e037615e80dd8b32037623d80dd8ff20ac2063c537018f0dec063cb31018f017c063c605018f01ac063c48f018f2b5c063c00d018f016c063c01f018f0c14063c04b018f23dc063c397018f21fc063c247018f087c063caa7018f0bf4063c905018f14dc063c05f018f2d0c063c05b018f0034063c06b018f123c063cad7018f11f4063c01f018f0c14063c04b018f1cdc063c945018f2cfc063c519018f2d04063c4851665025633c8094809714dc025c37b00972cc4025c06b0097012c063cb2f018f04d4063c605018f2a9c063c00d018f007c063c2fd018f14f4063c48f018f1ff4063c3ef018f271c063c03f1245012e00f804b801a012e0b0804b80b6012e2b1804b8a6e012e302804b954e012e247804b95ae012e23e804b85fa012e182804b817a012e404804b8ffa012e4d0804b87de012e46a804b954a012e599804b966e012e158804b8b6a012e242804b8baa012e0ef804b83aa012e5a0804b870a012a02fc00d00bf059400fc01f00bf159402fc56f00bf01ac02fc00d00bf016c02fc53700bf123c02fcad700bf11f402fc05f018f2d04063c0c701bb0bec06ecb3301bb037408cc52f023314dc08cc60502332a9c08cc48f023301ac08cc53b02331ff408cc80902330fbc08cc9230233259c08cc2b10233268408d40dd809e21a2063c47d018f210c063c8f7018f013c5a1405f8a6e017e247805f8b662b5a00fc537003f123c00fcad7003f007c02fc5b31681007e247801f8a6e007e006801f803e017e48a830e803f14dc00fc37b003f2cc400fc605003f2a9c00fc48f003f2b5c00fc47d003f01ac00fc00d003f14f400fc207003f080400fc2fb003f16cc00fcb33003f204400fc7fd003f017c00fc967003f022400fc3ef003f248c00fc105003f0ac400fc5b5003f00fc00fc919003f007c063c0dd018f04d4063c64f018f2cbc063c3850c0101ae438800c80bf14f402fc4cb00bf206c02fc23d00bf271c30f405b9426016e50a8b32807f256c59b4023830e2cca006c1c3001b054c006c00d004712dc011c03f00472d04011c5370047123c011c37b00472cc4011c02300b72d0c02dc92300b72cdc02dc60500b72a9c02dc1c300b714f402dc2e500b7211402dc5ff00b72bbc02dc5b500b704b402dc87700b7099402dc05b00bf2cbc02fc9c7165900fe29b803f891e00fe2428b3280472ccc011c1c3004700fc011c05f0047008c035c2e502a5017e0e1805f8bfe054a01fc48f007f14dc24e40238f56008e59b8023804600fe006803f891e00fe29b803f890a00fe5a0803f896e00fe1c5803f838600fe29e803f8a7600fe22a803f90f600fe02f803f88fa00fe297803f807e01ae158806b955a01ae0b8806b904a100a01fc48f007f14dc01fc37b007f121401fcb41007f008c01fc38b007f003401fc4b7007f14ec01fc53d007f070c01fc455007f21ec01fc05f007f11f401fc52f007f2cdc01fc11b007f054401fc19b007f0f1401fc03f00d716d4035caa70c0900fe5a0803f966200fe08f803f807e) (q (ReplayFast.packedGroup 6 0x69670f81a593aa069619381a58182164a0bac2b902eb27240ba419391ae064e5998193888605e634c817984de126a0bac21d035d05c623a8171970e0d2a0a8c6850aed0476247811d8b46292a06ecb4301bb0e2c21940c78dae031e1e18b5a816f3e4405bc72d016f0bbc05bcfe1016f0ec41d040a38cd6297a035c45702e901a659880698bee1b2a022c9d1168100be44a83a880170f94005cb1500170034005c00b005f2044017c809005f204c017c02f0af5002e06e800b96c6002e597800b816e002e598800b8176002e005804582ce01160068045902601160228069910201a630f8069896a01a62038069967e01a65388b40808b204c47a402f886e00be2ff802f84d200be082802f82b200be0b2815280170034005c17900170374005cb3300170dec005cb3100172f74005c00b005f2854017c811005f059c017c549005f2d04017c313005f18dc017cb2f005f1ac4017c813005f0f94017cb63005f0604017c38b005f0214017c00d005f0694017c881005f05b4017c02b005f040c017c825005f0d24017c51d06d9002e06e800b82ce002e1bd800b9662002e5ee800b8a92002e5a0800b801a002e08e800b80d6002e005802f88fa00be26f802f8d52028a005c81100172f74005c0dd0017059c005c37b00172cc4005c54900172d04005c38b00170f94005c00b005f2cbc017c181005f2d8c017c6b1005f1804017c1a5005f0d24017c825005f040c00bc02b002f00a42ee400b9fc2002e174800b82a2002e80f800b802e002e409800ba016002e456800b801600be7ea802f8f6200be006802f966600be5ee802f832600be59f802f81ba00be0b3802f86f600be598802f87ca00be316802f8ab600be404802f8c6e00be354802f8c2e00be3cd802f943600be223802f8fd200be2cc802f966e00be107802f805e01161bd80459662011631b80458e1a10da017c193005f2cfc017cb33005f0dec017cb31005f18dc017c017005f2f74017c6a9005f1ff4017c00d005f0374017c167005f1524017cb41005f0f94017c617005f111c017ce1f005f2024017ce07005f36c4017cd7f005f3404017c811005f333c017c9d5005f141c017c509005f1a1c017c813005f18b4017c55b005f1e6c017ca1b005f1fa4017c599005f391c017c2b5005f2714017cd71005f361c017cda7005f0f1c017ce13005f1cac017cb37005f083c017c8f5005f05c4017ce7d0089002e006800b9666002e5ee800b81ba002e0b3800b86f6002e598800b8a92002e5a0800b8716002e1f2800b9026002e446800b823a002e288800b8372002e597800b8d52002e50d800b91c6002e00b800b9afe002e0a8800b86f6002e680800b9022002e667800b8ffa002e4ea800b8a0e002e284800b9666002e598800b97ba002e06e800b82ce002e2a4800b9682002e1c5800b801a002e08e800b8372002e597800b8d52002e50d800b8c6e002e15a800b938a002e6b8800b9b0e002e0c9800b967e002e1f2800b8c2e002e223800b83ce002e14d800b8e82002e118800b8f36002e0f8800b9012002e703800b9b62002e343800b9442002e70b800b8026002e70f800b8e6a002e1fc800b9026002e446800b8972002e316800b8ab6002e174800ba03e002e805800b915a002e035800b9fc2002e768800b9e0a002e58a800b9fae002e2cc800b8f62002e59b800b9c8e002e040800b8ea6002e6d2800b801600be1e3802f9c2600be395802f8e9a00be176802f912600be063802f9cfa00be21d802f8ebe00be228802f800200be017806980d206ee1d581bb9d8a06ee6d081bb85ee06ee76f81bb968a06ee5b081bb9dfa06ee70781bb8d1206ee47e81bb8376070e38981c3875e070e7c681c385ae070e1dd81c39202070e36b81c3821e070e38881c883770dec0ddcb31037718dc0ddcb3f03771bc40ddc38d03771f440ddc1350377275c0ddc679037706ac0ddc0e103772d3c0ddcb0b037723ec0ddcaa30377167c11141b9830205f609e8600808b3b44022ce07008b36c4022c37b008b3404022c9d5008b141c022c509008b1a1c022ca21008b385c022c013008b1cd4022c3f9008b1d4c022c00b008b1d34022c2ed008b224c022cb3f008b059c022cb33008b2cc4022c549008b3c14022cb41008b10dc022c113008b030c022cb63008b187c022c92d008b01140becb2f02fb0d340bec2ff02fb18dc0bec6a902fb361c0bec70d02fb286c0becf8d1695031e0b28a26805f005c017c37b005f0034017c0dd005f0474017c193005f2024017c813005f18b4017c55b005f1664017cb37005f083c017cbdd005f059c017cb31005f1524017cb41005f0e2c017c13d005f1804017c373005f2cbc017c02f018f030c21b40179666005e5ee801781ba005e0b3801786f6005e59880178a92005e5a080178716005e1f28017801a005e08e8017962a005e0be80178306005e25b8017830e005e5978017911a005e2bf801788fa005e50d801791ee005e31b80179002005e5448017902a005e2978017935e005e4718017838e005e0dc801783fe005e10280178f36005e470801789ee005e2cc801782ea005e0d28017966e005e0b98017841e005e1b68017802e031e17280c784e2031a00bc283002f005c154419b96c610da0c9c3df032700340c9c4b50327204c446415182a2064e1ef8193801a) (ReplayFast.packedGroup 6 0x73624581cd9686073637981cd95b607364b381cd917a073623e81cd89a607361cb81cd839a149a0c3cb33030f29440c3c047030f2cd40c3ca4f030f2fd40c3c48f030f2b2c0c3cad5030f259c0c3c4d3030f2c840c3c18709df059c277cb2f09df1ed4277c7ab09df122c277c4ef09e30aac59b44ef826a13be59884ef966613be31b84ef8f2a13be5a184ef93ae13be35184ef904213be176892e876b0f1c1dac3b509df36cc277c3951b41138657184e1903610a225dc10309772e1c08344b38c3e263a24ec359093b2c4c1e1449b8f7a0bd2240cb43090323fc299447b862611ee14384ac88f31ed423cc7ab061111d65e88475808e11d65988475817611d63388a0485eb237c59a40c78f6a064a057cb33015f1c5c17a40638cf6018e45780638a12018e060806385fe018e09380639b4a018e1e380639c32018e19780639b12018e6d08063968a018e70a80638e72018e3a980638eea018e28580638eba018e39e80638d12018e1d780639c22018e39980638e9a018e3af80639d96018e3bb806388a2018e17e8063818e018e19780638d12018e1d780638776018e03180af897a387a043c087015f022c057c0af0995037650f80dd81ba2d02036c27b00db01b413f446f966e11be552846f869e11be3c6883488bf206c1854455901e011a223c4470851112601b8449814a1842223c81b15c510ee10184ba88670e6c42e442d82ca10a6011830a83431efc0d044278f36109e15a86d486430c84213c41f146110865a184218fb610862248b40883b28045a0438796860e1e1f0838687370f941cdc3e90735100e59b84038b92100e552840396261072200c37b08032ce4200c15510c10a161378285850a27121fac24d07eb09cc4e243ef9d8e076a1f3cb3707cf21444c3439b87362cfa0e0c66f0381046608c8b32825f04bc5a4433784360cda1f1caa715b90f1638e804687872a941e1c4e7078711f456d43a3966a0e8e10a83a2838308840e043bf96262dfa0bac17516690176206805c84ab095459943b788f22d0a0b8c171168503fe0ac80fe831312cc0c4434594b60d121d8c08914f50eae01d87668017002c40c438d8a0e2d9a19bc225066d0e16409800a86e72d241b9c3e90de90d8e16f836390820c321aec8a306bb08c4398410b967e042e768810b9146042a1a5c3e50ded0cde357833783e22cc2132c265066f0f8c5a1431f948e23da18bc7b1062f22b418bc6db11150c3e395830f8e660c3e70f830f9c1e0c3e25e830f877e2d12182c117060b15ec182cb3f060b0f9c55a42fd85fe0bf6414835a85f7293417dca0f15bd0bde107842885df2f243b042ed96720bb616e830c85cf1cfc173c40505cf0ee451742e594e60b964a0848c823b047409242c58086280a10bc259042f134410bc217058b1504263411994360462158c94d05632e1415f42a995c22d020dbc785036d0a062ef82c4846b2cc411ac63f0d8d08b61cb822d871608b65128480843f2cc410fc54b0d8d06ae0d5879a843b202c0054205927a08164a389f883c7078c5994015966e00564ef80158ef200565b0801483ff1ef418f41f199d207c64818ce683cf2ce40f3c1650a3d002e00581e790122cd20efcec903bf3b040efcee3114902fe19080bf817e0eda0edcee103b73b7c0edca9f1d8104060808b4883472d0c0d1cb3503472cc40d1c12d034725b40d1c0e1034725cc0d1c4c3034724343f8415395621312006cb43001b2514301400b9012002e0d1800b9692002e005800d968600361bd800d96620036378800d804600360a9800d801a076e2ff81db886e076e4b38b3283a310342dc41a39692068e00581a3964e2d0a011c873004721b4011c865004721c4011c80900472cd4011c0230347204c0d1cb490347002c0d141c9969207261e985a883472d0c0d1cb3503472d240d1c00d0347011c0d1cb31034707240d1c1670347242c0d1cb3f034704b40d1cb330347259c0d1c2ab034710dc0d1cb37034708540d1c24f034717bc0d1c97303472dd40d1c9d9034717dc0d1c76903471d940d1c945034720dc0d1c571034724240d1c5610347183c0d1c7610347068c0e8c74103a3218c0e8c885057d072659a81c99692072600681c989a207264b38b328047008c0e4c813169103b65a180ed82ca03b636880ed869603b60768498831f109c59b40239012008e59a80238016008e5a18023801a008e43980238392008e011818f9666063e50a818f9026063a011c80900472cd4011c04700472cc4011c86d0047008c0e8c87103a320240e8cb3503a300340e8c4d103a3259c59941c99012072659a81c990da072623e81c9801a072643881c99666061e02381879662061e59a818792ce061e0c384d083832cdc0e0c1d1038307040e441d5904e1e6a0e4c5f70841071e59b81c793c2071e1ca81848387139c34941bb883e0ae20dcc21504ad06be59f81af9da206be1188a68834b22bc0d2c509034b1a1c0d2cda5034b0f1c0d2cd71034b361c0d2cda1034b2d140d2ce15034b1ccc0d2ce11034b0ebc0d2c9d507e906167228185915e061628481858d0e06160c281a59b4a06961e381a59c3206966b881a59b0e06966d081a5968a069670a81a58e7206963a981a58eea069628581a58eba069639e81a59c1e069639981a58e9a06963af81a59d9606963bb81a588a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec43040839b620f1a022c37b008b2ce4022c045010705544f3404586f6011659c8045808e011652c8045809e01160418045962601165a1804582ba0116185804593c6011643080459666011659b80458b7a011605a8045936a01163b8804580de011659f8045906e0112037ca5100df2d24037c4b500df0f7c18e4045808e011652c804586f6011659c804594a201165a48045810601165898045968601160ae804593c6011659b8045809e011643080458f6a01162de8045918e0116323804580de01162478045869601163b0804585360116485804589ee0112041c37b01072ce4041c04701072944041cb4901072964041c04f010702ac041cb4301070574041c9e301072184041c30b01072cdc041c7b50107206c041c65b01072ccc041c5bd0107080c041c60d010726d4041c8c701072cfc041c771010727b4041c34b010502ae1bd80ab967202ae0aa80ab86f602ae59c80ab808e02ae52880ab969202ae52d80ab809e02ae4f180ab90c202ae18580ab966e02ae16f80ab903602ae12a80ab8ab602ae2ac80ab8a1a02ae4ab80ab92e602ae0e080ab8c9a02ae02380ab8b7602ae04280ab827202ae09f80ab81560a3e2088ada84ab0dec12acb3904ab011c12aca5104ab2d2412ac30b04ab206c12ac2df04ab218412ac7b504ab278c12acb3704ab296412ac48f04ab013c12ac11704ab1e4c12acb3f04ab080c12ac5bd04ab2ccc12ac0af04ab26d412ac8c704ab1dbc12ac76504ab1dc412ac6b304ab13bc12ac61504ab25f432840b586f602d659c80b5808e02d613b80b58f761452037c37b00df2ce4037c04700df013c037c26500df2a04037c0b500df2c4c037cb4300df0574037c8bb00df2d04037cb3300df0c2c037c49700df09c4037c25500df203403740b5808e02d61bd80b5967202d652c80b5809e02d605a828f96660a3e139828f878a0a3e0aa828f93c60a3e24b828f918e2cda05ac047016b294405acb49016b0dec05acb39016b099405acafd016b0c7405aca59016b123c05ac983016b12d405acb33016b2cfc05ac3c5016b055405ac6f7016b0c2c05ac497010718543b0404f86f6013e59c804f82aa013e200804f86f6013e4f1804f966e013e552804f93ce013e1bd804f9672013e101804f8f6a013e201804f9666013e50f804f9682013e023804f851e013e3ad804f816a013e01d804f8e3a013e505804f9436013e23e804f884a013e16f804f8756013e462804f8526013e277804f92fa013e1c6804f89f2013e041804f88d2013e485804f9276013e070804f967e013e3b0804f868a013e37b804f9062013e597804f809e1fba1c6c37b071b2ce41c6c403071b2ccc1c6ca1b071b011c1c6ca0b071b10941c6c2df071b23141c6ce7f071b1fec1c6ce1f071b1d6c1c6ce05071b36c41c6c9c5071b080c1c6cd7f071b0c0c1c6ca21071b385c1c6c735071b39141c6c753071b1dd41c6cb37071b0e541c6cda5071b0f1c1c6ce13071b1cac1c6c74d071b1d7c1c6c451071b20341c6c9d5071b333c1c6c38d083735c420dcd8708370c9c20dc90108370fbc20dcefd0837004c20dc3f908371cf420dcecb08371ddc20dc00108370ba420dc7b5083702d420dd00b0837287c20dcb410837285420dcfe1083700ec20dc71d0837123c20dcad50837242c20dd01f08372cfc20dced10837106c456442586f60c2a20dc28f083709dc20dc93b083708c420dc8cf08373b0420dc7b108373b6c20dc9a708370f9420dc41b084b1c1c212c34b084b25fc212c291084b1d84212c2971615100e1bd84039672100e0aa84039692100e59980b586f602d659c80b58eb62632058c9190c01020e27c8083959a020e1bd80839672020e0aa80838b66020e5a080838162020e23e80838616020e16e808385be020e0238083942a020e50d80839416020e2698083851e020e04180b5816a100e597840393c6100e2348403918a100e149840381c2100e1a28403967e100e21c840388061d5a041c37b01072ce4041c15501072184041c5b301072d04041c28f01070c2c041c2030107282c041c0b101070eac041c4d30107286c041c4f901071094041cacd0107011c041c80d01070b74041c7b501070b7c041c9e301072ba4041cb37010711a4041c8c5010710e4041c27701070a4c041c4ef01072cfc041c97d01070384041c83701070d14041c76101072cbc041c60f0107186c041c08309fb268c35544f986f613e602384f987c613e6406812489ef0dec27bcb3909ef055427bcb13051d13c62c684f189ce0742277c9790525134e4078b34809f2d04027cb37009f2ccc027c3dd009f0f4c027c3e9009f0ae4027cb3f009f0744027c40d009f185c027c60f009f186c027c0f1009f2cbc027c9a3009f1804027c835009f1e6c027c6bb009d0ab659a82ad8bd60ab65b182aa830f205c0c341cd9686073636881cd855a05c20c3cb33030f29440c3cb35030f2fd40c3c48f030f2c840c3cb2f030f061c0e6c7ab039b0734269c4ef09a7083c269cb3709a72944269c04709a72cc4269cb3309a718dc269cb3509a7259c269c13509a7134c278c82116e113be52884ef966a13be4b3835e839b008c43d418794a2061e02381879662061e5998187891e061e59a81879642061e59781878c6e061e0c381cd97ea073659c81cd824a073655381cd8406) (ReplayFast.packedGroup 6 0x2d040a5c085029727dc0a5cb3f029702f40a5c0310297062c0a5c315029727cc0a5c389029712e40a5c5fd029714bc0a5c36f029705cc0a5468f959220ca24fc49f09091a2e247868b9426127e5fb8ad884330ae410cc9c904310ace58482b397e62c02048cb3501232cdc048c20f01230b4c048c2ab01230acc048caad0121052e4fb814b967e052e2ea814b965e052e2eb814b9682052e18a814b80ae052e0eb814b8296127a342c15901691a06100868185c20c2233fcad90cff2fd456d409b813619fe5fa8328880b14742f043b98bce2162047c405011f0ee4047467d9ef619f67bc867d886219f65a189748cf304d459746459392191217dc2fb0f6d189e59b86278bee189e15d86278d5a17821fdc3bb07f7009c313404b8e3e012a047c3fb011d01de5a18077933201de03b8a488cef021433bc5d50cef175c33bcb2f0cef2d0433bc38b0b5919d63cd8675904e144a313c6590c4d023e04786758d6a13b230dc5d50c350e1e20c83868ce3035c338c8250ce31734260c3dd0983107c260413f87d204fa337cb330cdf1c742a441798bae05e2292c6170a49106e28e841b8a32106e308841a8cdb2cfc336c60f0cdb22844e84649967e19262b086498bce19263078862890729ac241ca6d0c91054e59b81538a3a054a0eec1dd09050e062c5838187020af2335c1b50bdd19a64da830c882f15f420bc09d082f14bc20bc2b9082f272420bc41711c1198616e84288cbf2cd432fc2570cbf10dc32fcb630cbf183459744478baa2cba0ccc59303332a140cccb230333111c0cccacb0333123c0ccca1503331ebc0cccb35033310a40ccc2df03330b4c0ccc2f30333197c0ccc1990cc30984330c4370cc302f4330c60d165d197e59b865f9646197e526865f949e197e30a865f906a197e3b88886888f2854223435d891e0d763ef82558372057610a819a809f013c0ae406384aa018a17ec25505f9087e1ae815c808b011410f411982320572187c255061d08b6116815c802b095400a4235808a08d2102c04504091976481815c834701140d140a3814605720e1c1c302b9025604a815c8993011426441e183c205720e0c1c102b901a60228068803f011400f403f807e05720d2c2550349119e233815c8cb701144d941c784aa071e0e3815c830b09540c2418f831e05720f8c1f102b90d6e12a835a8cb309545b042ff84aa0bfa284c2550a11124e249815c8caf1f3c0ae4123808a048a038c07102b919560228ae68ca32afc0ae413382660572326c04514c901d612a80748c9701144ee46498e62057231fc6c502b918f602288bc8c7728d40ae4637940e057231ac04513f118ce02288c285e70bcc0ae4631808a26ca317c0450d8d18ae48f815c836b06d40ae462993c20572312c04512c1092602282488c4701144eb4195832a0572310c6a902b90e3e022838e8c37011448b4619920a057230ac92902b9171e2e3815c8c270114476461192420572197c255065d1836354815c88e311c40ae45f78bee0572302c2f302b9179e2f3815c823f047c0ae4135808a04d22fec5fd02b914e629c815c8a2f145c0ae454f808a153a2b0c56102b9161e02285868a97152c0ae45258a4a05722a4c54902b9140e02285028947011425144cd899a0572267c045099d130e261815c8bff18cc0ae45f58c5e05722f9c0450d990de61bc815c8bc3011436445d98dde05722ebc63f02b9175631b815c8b931b9c0ae45c58cea05722d4c67d02b91666371815c8b2b1bac0ae45938de205722b7c6c102b9159e374815c8acb2f3c0ae45638cde05722abc67902b9154e338815c8aa319dc0ae453f8d4a057229dc6a102b914b634b815c8a531aec0ae45278d7a057228fc6b902b91476351815c8a331a740ae4513808a1762282c0450d95140602286c689fb011436744f98d2a0572173c8fd05cd13de589891489a70574269cb4309a719d4269c66b09a72df405141b983722cd21b2c15d06cb056451b40d580aa035625b80d586ca0352239c26508e7294c2bd4469808a23e222aca1902b90d961cd8364884b0574212cb33084b285c212c63f0625108602284218db2057220dc59f152d104601182ec83af05740ebc08503af18fc0eb4403842610da0f2c1e510ed100614f8838878b09941e2c48f078b156c1e2ca7d0af50e360b28428837716e40ddc1d103750d861b08b3e86f70594214434b808a0d2e0ae834b81760d2e30f834b917e1b221a2c55b068b2d0c1a2c3e5068b10b41a2c559068b09c41a2c105068b187c1a2c409068b11cc1a2c4310a190c765a1831d81c221fa14dcb4305372c6c2b8428f96262d0a12ac0451a0105760228b3082ab13cc013413f80ae040a09cc2890219024604885c4816b0b4c21440ab817602ae5e88104809f2424027c8fb0ac1011e38e8b32808b0dec022cb39008b013c022cb33008b0554022c139008b2d0c022c045008f1154023cb49008f0f94023c3c5008f02d4023c0ab008f1ed4023c421062501160228047809e011e5fb804795b2011e09c80479686011e1bd80479672011e0aa80479666011e0278047808e04fe430813f8b7604fe210813f961e176a09cc139162502d605a813f808a04fe027813f86f604fe092813f954e2b7a09cc37b02732ce409cc15502730c2c09cc81b0273011409cc04f15c502d640680468157)) (q (ReplayFast.packedGroup 6 0x1a61128069843601a63638069966a01a61468069818e01a6342806980d2054610781518c7e05462db81518bae054605d8151886e05462a181518a8205460a8818f831e164e2f2859396a6164e50e806a82a3175c0a8c0c702a31a1428240c78d8e031e59a80c7851a031e1c280c78bae031e0a880c79686031e11280c78436031e59b80c780d2031e11a80c78b26031e0ac80c78466031a146c151051b2d0c146c28d162518fe0a8863f968618fe10d863f844a18fe349863f8c0a18fa363c5d70d8f0894363c21b0d8f0e14363c6c70da71b4c36fcb370dbf01a436fc2350dbf056436fc3090dbf0b7c36fc7d302a51b4e36386d3870a1b4e169830c8d8f16dc363c5d70d8f287c363c7b506251a4e1c2869385a60c3231fc069166d16de2db863f8e3a2cd22dbc5d70b6f16dc31fc6850c7f2cdc31fc2350c7f164c02f45b7844a16de10d85b780d216de59b85b7841e16de02f8122846b14742f04151870a054659c8151966605462eb8151943e05460a88235846a16de05d85b78b6e18fe59b863f803e18fe36385cb9672172e0ac85cb966e172e55585cb800a172e1bd85cb90ce172e31f85cb8b961a4e587869395c61a4e52886938e022cd22e5cb490b971b6c34945b785a60dea11ac385046b2ce411acb33046b175c11ac2350b6f10142dbc1590da505465998151943e05461c28151967205462db81518a3a05461258151966e054656c815185a60546247815182a2172e2e586df846a1b7e0ac80b48b97154c2e5cbd10b970ab459745b7966616de50f85b7870a16de59c85b78bae16de28285b78bc216de0ac85b7817616de2b285b782a216de40d85b78cfe16de56c85b7969216de24785b787ca16de08285b784e215ea056c057015b02b42e5454794a212320a8c38502a316cc0a8c16502a3086c0a8c22902a30c240a8c7b502a32ccc0a8c54902a3175c0a8c54702a302d40a8c66f02a31c840a8cb3702a316dc0a8c09b02a310140a8c1510751151e3da85468dbb123c155428d93860a36125828c8d8f147436346db84e2174a322c64516691b661c286d9841e1b664f186d989fe1b660ac86d98bca140236acb350dab14dc15646d3966e1b4e16984288d9f2ce4367c5d70d9f287c367c5bb0d9f0c24367cb130fed1b366bf82fc833f361c0cfcd89033f35fc0cfc19f0cb1164e1c285939672164e10d8593844a164e10a8593841e164e59b859380d2164e4338152818f086c063c229018f0384063cab1018f02ec063c385018f2ce4063c691018f031c2c9c8670b27054c2c9c2930b271f742c9cb190b271b1421b43298a0a0ca60ac830a851b2d0c146c28d06530564194c59306532ce4194c3290d9b2cdc366c2d306150ca650f832986522c4a365c48905711b2640b8b488d8f175c363c2250d8f086c363c0690d8f15942f046c58a6e2d2214dc9070535159e0ac85678ace2182361c3850619107620d841d8d82107609a841d8d2e107620e8b2e8d830994360ca5311191afe70386bf8fce381235ec02306ef00ec56c428d8bae1412017c28d005f00bc1bb468b891e1a2e34586bd8076008a35dc82b0be5191e5898ada8aeb1aec2bacb330aeb1f9c2bac5750c8f14dc323c48d0c8f2fdc323c03b15b115d635d8575870a15d624585758f6a15d60b28575885a15d61f28575966615d632385758e3a15d64078575901a15d62ba86bd8c5a1af625c86bd84e21af63e186bd8b821af63b086bd965e1af61d581948c8f0e1432346bb901e2d2235ccd871b4d023e39f808e8d6b209c2f043f3942e0fca357c51d10dd1aae29488348d53203c2ed46a58f6a1a963d583068d431ddc350c8930d432a7c764451385ba0dea246cb330047008c246c48d0a270e14289cadd0a27206c18642058c22081610285138126144e1758b2e891b0e1459c44858176121605e8485888e144a229cef308a723a418b43e394ea123200cc3e500332d0400cc38b0033130c00cc551003302ac00cc2cf00332cbc00cc0cf0033153400c42478baa091e59782479682091e1c5824788a6091e06582478cee2092011c24700471a64011c02307c71f841f1c3e30249091e1238485890a1a860ac86a187c61a8635086a596921a961c286a596721a9609286a58b8a1a962f986a585f21a9656e86a5859a1a9640186a5954a1a9659b86a5841e1a964e3803e890b0e14242cb39090b2b7422f424795ba091e3548247870a091e1f18247848e12165a184858b2a0492123c6a1048f2d24123c385048f1214123cb41048f2b74123c3e3048f1aac123c125048f184c123cb2f048f2804123c12d048f091c35246ab95ba1aa61c286a996721aa60b2845e8d4b2d0c352c3850d4b2ce4352c4f70d4b25cc352c4d30d4b18642f946a381761a8e1d683128bcb1ed42f2c05f062517462f285d08d43205c350c6990d430f8c350c023024905be0b78b428d3f0e2410440698bae01a2135c26b1c3d01962c2806580ca131a34ec4ad166d064e59981938bae064a34cc38516711a5e2eb85048d2b0e1434ac03b16711a4e1f2810482732cfc09cc84f027304e442c4669966e19a659c8669812e19a627a866985be19a21efc4b907bf27ac1efc9ed07bf0f7c59f464d96861936326869389461a4e2ca86938a3a134a1efcb4907bf0f7c446469182b221820a5c5d502972cbc0a5c5d70297) (q (ReplayFast.packedGroup 6 0x14040fbc24b03ef02ec0fbc6dd0d79026e010809b80b6026e59a809b870a026e59c809b9666026e04d81f7966e07de156868a8137008404dc05b01372cd404dc38501372ce404dcb330137147404dcaab01371af404dc48f01370ab404dc09b03ef063c0fbc78d03ef258c0fbc91d138d063e28e818f8042063e11a818f8a0a063e05d818f82b2063e2b283b081370e1404dcb3901372ccc04dc05b01372aac04dc6bd0137123c04dc09b0391016e59a805b9666016e010805b8a6e016e0fb805b966e016e28e805b870a016e59c805b80d2016e5a0805b8062016e109805b842a016e002805b82a6016e16f805b90ce016e0c7805b86f6016e597805b9686016e02d8241864209060e482b883ef00840fbcb3503ef14dc0fbc38503ef2ce40fbcb3303ef1b540fbc0b503ef0aac0fbcb2f03ef05640fbc0bb03ef175428041ef902e2d220aac38502ab26d459c40f9968603e64aa80f98b2a0a32010cb3500430e14010cb390043008407ccb3701f30b4c07ccb4901f303e40aac48f02ab031c0aac30b02ab05640aac00502ab150c0aac20f02ab2ccc0aac15503df07bc0fbc16503ef20940fbc28d03ef09940fbca5303ef040c0fbcb3f03ef015c0fbcb2f03ef17540fbc21b03ef08940fbc5a303ef0ca40fbc65d0b6907be40b8b4882ab2cd40aac38502ab2ce40aac02102ab2cdc0aac2d302ab0c2c0aac15902ab259c59940f9870a03e659c80f9804203e659b80f985a603e659980f9855a03e615580f9965e03e605d80f98baa03e61c280f8829729ac0a5ca2b161503e65bd850080432d24010cb3500430e14010cb3900432ccc010c51d00432ac4010c02101f3026c07cc0c701f3123c07cc05f01f30b7c07cc03101f30c2c07cc21501f3083c07cc1590c4903be17780ef8ec203be02c85f0802b2cbc00acecb002b2cd400ac385002b39fc00acdb1002b2ccc00ace07002b01a400acf05002b2d0400ac229002b086c00ac8d1002b0cdc00acf8b002b02f400ac253002b116c00ac18b002b060c00ac8a9002b35fc00ac7b1002b361c00ac327002b240400ac169002b0b4400ac2b1002b0054077c1ef02a9017e59a805f9666017e063805f891e017e558805f8a3a017e48d8031966a00c621b803184ae00c605d803196c600c622385e080432d24010c38500432ce4010c06900432d04010c00500430084018c03100bf2d0c02fc11300bf059402fc4990fb500c659a8031870a00c659c8031956200c659980318a3a00c602f8031886e00c648d803185be00c61c6803180b600c60ac803080b72c6402dc21b00b708a402dc0e100b701a402dcb4100b704b402dc2e300b500c61c28031967210a2010cb3500430e14010cb3900432ac4010cb3300431474010cb4900430014010c21b004308a4010c48f0043150c010c02100632d0c018c0e100632c64018c86f006300c4077c05b01df0564077c59501df1664077c5d901df14c4077c82501df03bc07cc87901f3256407cc1f701f3156c07cca6f01f3017c07cc4cd01f3244407cc05901f32cfc07cc9f701f302d407cc86701f320d407cc91b01f3090407cc9a301f3249413e405f800a017e10d805f817a017a077c15901df0014077c21b01df03bc07cc2eb00bf111c1a5405b9686016e58c805b8436016e114805b81c2016e28e805b800a016e112805b88b2016e32d805b826a016e096805b84ca016e4aa805b8176016e597805b967e016e02b898080632d24018c02100632d0c018cb190063086c018c22900630384018cb3500631474018c06900632d04018c2250063016c018c1590063196c018c503006304d4018c12d006302ec018c08500632cbc018cb3f0063060c018405b870a1362010c38500432ce4010c02100b7056402dc86100b7080c02dcb3500b70e1402dcb3900b7008402dc15900b702d402dc30b00b72d2402dcb3300b72ac402dc51d00b7219c02dc83500b71da402dc77100b7117402dc05f00b7001402dc8f100b7150c02dc86100b71ed402dc32d00b7052c02dc0f900b7246c02dc49900b7016c12cc76104b30e1412ccb3904b32ccc12cc3ab0b95052e002814b904a052e599814b8996052e2e0814b8176052e597814b8baa101202fc8171691008610d8021844a008631880218b26008628e802180be0086010814b826a2cba02fcb3500bf0e1402fcb3900bf2ac402fc51d00bf246c02fc2df0719008605d802180d200865a080218832008659a80218a820086599802184b200860c080218042017e3da805f8f5e017e1c5805f89ce05f2010cb3500430e14010cb39004302ec010c2590043017c010c06900432d04010c4190043150c010c0050043052c010c313004311f4010c6c9004317c4010c38d00430594010c82500430134010c02b00430074010c02900430b64010c2db00432664010c5dd00431684010c0a9004300841c1414b966a052e1c2814b9672052e05d814b84b2052e0c1814b80be052e599814b9692052e002814b8436052e114814b8baa052e2db814b8aee052e2f8814b871a052e0a583018d060c0602c830185be0c0618083a38ec20e8e4d883a382a60e8e0f483a28b6f205c5a44593870a164e59c859385a60e32146cb43051b2c6422c418f8a3a04d20a8c5d50469031e587848c80d32ccc034c069018f0e1459c4069818e01a634280698246) (ReplayFast.packedGroup 6 0x7de5c381f7870a08ca0d0c5d5034328441cc418f844a063e106818f844e063e552892e82ff2a943794151870a122a08ec5d50c6501e609a811c80d31144034c3ef00d33bf4034c67d00d3022c034c07900d32d04034cf0500d305fc034c34d00d323f4034cef700d32d94034c7a500d104d624781358a6e220a03ecb4100fb246403ec31100fb180403ec07d0669026e1cb86008017002c59940699f2a114a005c00b00d30e1459c40559686015658981688017026c005c13500172d24005c05500170564005c00b00d301a40a8cb4102a305940a8cb4302a305440c7cb2f031f28040c7cb1302d3086c0b4c22902d32dbc5a14135901e002a02ac13500a9054e3b2815390a620d209ac80d0015015602a8135968604d604d8135801604d60348135968204d6002813582a204d659781358d5204d610e81358b8204d659c8135904a04d62098135801604d65a181358d5204d60348135968204d61c586d080ab026c02ac51d00ab002c02ac00500ab05a402ac15100ab2cbc02ac0ad00ab2cfc02ac00b00ab026c02ac055026b2aac09ac13502a72e240a9c64702a72aac0a9c05b02a71e340a9c7e3046904d610d8135844a04d61148135826a054e0a9818f85a6063e16f846682a704d421440559626015600580558136015628e8055843a015659c805593c6015602a815388f2054e16f815382a6063e558818f906a063e3c2818f8fa608d202ac00b00ab026c02ac51d00ab087402ac9e300ab1c7402ac055031f27c40c7c9ed031f231c0c7caab031f27c40c7c9ed031f025c0c7c833031f1eec4a640558016015604d80558a3a01560b48055831e01565a4805582a201565978055800a015603480559682015633880558b8201561e9805587ba015615c8055906201562e68055820e015602a81a18e3a06864d881a18ec206860c781a19692068600581a18136068628e81a182d206860a881a1965e068600281a180d206865a081a18ce206862e081a1843a068659c81a18d52068613281a18436068611481a18cc2068605a81a18852068616f81a19562068607081a191d6068616481a182a6068658381a1906a06862cc81a18bb206860d081f78ab607de4d181f78e8609f20c7c80f001505462a8815082db107c05f4145868205160b6814482d32f440b4c5950be5026e04d8169969205a6407800a820b2c440824135967204d610e800a820b285456d40b782b202de529828c81372cdc04dc69901370b4c04dc37b01371a6404dcb4301372c4c04dcb370137002c04dc06901372d0404dc2290137086c04dc685013711a404dc59d097d017e50a805f96222b8a02dc3770919008677e802191fa008677c802196ca00863d280219f2a0086779802189220086474802185d200861fe8021816e22b2005cb3500172ccc005c38500172ce4005c0210017016c005c00b00bf2cdc02fc68b002b0ab400ac4470135002e59a800b8016005602f8015842600565998015870a005659c801580b6005628e80159556005635e8015891e00c2005c05b00172cd4005cb3300170054005cb2f00171754005c38500172ce4005c021001714f4005c09b00172cdc005caa300171af4005ca930015026e4f1809b8556026e0ac809b81761402005cb3500172ccc005c01500172cbc005c5d500170084005c21b001708d4005c01f001702ec005c55300170564005c3dd001704bc005c105001709c4005c279001711e4005c11900170ea4005c00b0137217c40e40158042005659a80158a7a00565998015870a005602d8015a03e005673f80159b62005670380158026005603480159e0a00565a08015866e005645780158a1200561148015843600564688015819200563588015855a005622d8015968600567c58015966e005672280158a3a00561ca80159556005633d80158de6005670b80159fc200563ae80158212005639e8015802a026e251809b8a06026e667809b82b2026e4ea809b87ba026e060809b958a026e17f809b833e026e366809b824e026e6d3809b876a026e16b809b9c26026e480809b8e72026e187809b8ea6026e3a6809b8eea026e3af809b8d42026e04d8135a01604d62448135828604d6174813582d222b204dc38501372ce404dcb330137016c04dc6bd01372a4c0104015966a00565998015870a005602d80158042005629e8015855a005603480159682005635880159686005659b80158a3a00562ea80159cfe005672280159c0e005600980159b6200561ca80158cf6005670b80158eba005639e80159556005637980159fc2005680f8015866e005645780158a12005632380159626005650d8015941600563c68015938a00564b18015923a00561bc8015827600566b880159c3e00566d280158e6a00561e380158ea6005670980158eea005639580158d4200563a680158ebe005600a809b813604d68058135915a04d624482e881372cd404dc38501372ce404dcb330137016c04dc021013714f404dc2ad01372cdc04dcaab01372a4c35e405f966a017e599805f870a017e59c805f8042017e02d805f800a017e15c805f826a017e597805f8136017e169805f85be017e59b805f8d16017e28e805f831e017e02f81f788de07de47a828e826b2ccc09ac385026b2ce409ac05b026b175409ac18f026b2cdc09ac0b5026b056409ac13503ef)))) (q (q (ReplayFast.packedGroup 6 0xa6015802980520dba05bc179016f013405bc1b3016f0e1405bcb39016f294c05bc159016f120405bcb41016f14dc05bc57f016f14bc05bc8e1016f074409b407b800e01ee0bc807b968601ee58c807b809a01ee0ac807b809201ee269807b817601ee0d9807b804a01ee29b807b808a01ee597807b886e01ee59f807b896a01ee09f807b87d201ee134857e80930114024cb2f009306cc024c025009314dc024c007009302ec024cb33009305e4024cb4300932c64024c38500932ce4024c04d00930564024c005009303e4024c0b700931164024c96d00932cfc024c265009321fc024c057009312d4024c13f00930e5c024c339009315fc024c41d0093029c024c3190093086459b404582f201165a18045963201160038045809a01160ac8045801618aa012c007004b05e4012cb43004b2c64012c04d004b0564012cb35004b16a4012c563004b2a7447540078366001e4078007966a001e29b80079666001e0bc80079686001e58c8007870a001e59c8007809a001e0ac800784b2001e59780078466001e10a800784fa001e59f800794a6001e48980078902001e2f78007825a001e42e80079682001e4be8007829e001e0b08007817a001e1cb8007941a001e084800789a2001e34d8007800e00963da80258f520096186802582fa00961158025827a009640f802585be00962808025808a009609980258f0a0096160802586de00964c38025834e00960128049853a01ea003c27d000f2cfc003c179000f2d0c003cb19000f0134003c159000f06cc003c385000f2ce4003ca53000f2174003c909000f2ccc003c80f000f2cd4003c537000f0964003cb2f000f09e4003c371000f04b4003c973000f25f4003c481000f2d04003c5ef000f08cc003c215000f0124003c20f000f2cdc003c65b000f2a94003c799000f1d94003c9a3000f2a4c003c64b000f001c146c761051b1d04334427d836609f6407827d966a09f629b827d896a09f61f4827d8afe09f612c827d965e09f605e827d846609f6134827d902e04fa13ccb3504f306cc13cc537164109665998259809a09660ac82598baa1402024c04d00930564024cb3300930904024c1b30093203c024cb35009314dc024c38500932ce4024c47d00931954024c50100932d04024c08500931754024cb2f00930964024c9cb0093012413cca5304f3053413cc32104f3077413cc27904fb0f4c13ec27d051b2094146c817020509f60bc827d968609f658c827d809a09f60ac827d825a09f64be827d966609f63c7827d80b209f6335876084f3044c15c4049836601264078049965e012611980499682012659a80498a6e012659f8049896a01261c480498552012618a804980ae01260ee8049883e012619f804884b32ccc12cc04d04b305644b342418f22140211ac947046b2954211420b966e082e30a84c480932cbc024c2b90093272402441dd968207760e881dd881a1e7a0d9c17903672d0c0d9cb1f03672a4c24640b9837a1892026c385009b2da4026ca99009b0e14026c04d0173278c59b4073968601ce2f980738bc201ce2cc80738baa01ce2eb80738a9601ce5978073968201ce1648a00809b2ccc026c80f009b08d4026c385009b2ce4026c179009b2d0c026c30b009b279c026c2df009b0134039c48d00e7117c039c48f00e7293c039c61500e7246c018404d9666013611a804d8a6e01361b8804d8172013611a804d870a013659c804d93ce0136185804d85be0136407804d82f201365a1804d831e013640b804d966601361c2804d967201364f1804d892e0136185804d85be013629b804d8bfa0136552804d8366013616d804d90c20136039804d822601360ee804d898a01362fb804d859a0136105804d84be0136120804d810a01362ea804d8bae0136294804d965e01365a0804d92ce0136255804d87620136083804d85720136026825980560966206836884830e14120cb3904830c2c120cb3304830eac189420b8a6e082e1c2820b9672082e24b820b8756197a0eec21503bb209c01841b3966606ce41c81b38f3606ce10a81b38baa090205cc235017314dc05cc38501732ce405cc9e701730c2c05cc2df01732ccc05cc4970173278c05ccbdf0173203c05cc17901732d0c05cca890173205c05cc37101731d8405ccaa501732c2405ccb07017325f405cc0b9036706cc0eec21503bb10dc0eec03103bb259c0eec82703bb14a43cd41b3841606ce5a181b3898a06ce41c81b38a7606ce3b281b383ba06ce2a581b38bb206ce0d9863c8173183c05cc60b01732cfc05cc0b9165d092e268824b8372092e05e824b92ce092e41c824b965e092e2ec824b8c16268a120c233165d08d64078b34843b1ad43cd4179966605e610e8179901e05e659a8179870a05e629b8179967205e640b817987ca05e60b28179891605e621681798f6a05e616f817996d205e61b8817997be05e611a8179953205e6544817993c605e659b8179954a05e65848179960e05e612081798afe05e625a8179967e05e64f781798ec205e614b817982f2092e5a0824b8832092e383824b92fe1f6a120cb3504830e14120cb3904830594120c42d048314dc120c34504830984120c99d0483259c21b4235870a08d659c851284672cd4119c5370467066c4b4421d9532087654980228437295c10dc8851045) (ReplayFast.packedGroup 6 0x1fe70b807f8eba01fe39e807f966e01fe314807f915e01fe284807f949a01fe599807f8fda01fe4e2807f827601fe6d2807f878e01fe709807f8e7201fe3a9807f8eea01fe350807f869e01fe50f807f9e0a01fe5a0807f954a01fe082807f9fc201fe59a807f817a01fe0ac807fa03e01fe3cd807f8bea01fe294807f900a01fe237807f906601fe0a9807f9c3e01fe16f807f90ae01fe10a807f93aa01fe22d807f8e5601fe103807f840201fe101807f84a601fe060807f8e9a01fe6bf807f831601fe0af807f8cb201fe3af807f915201fe03f8187864e061e344818788a2061e44c81879df6061e4808187875e061e47e818787de061e1dd81879dee061e36b818796ca061e08781878f4a061e779818791d2061e1fe81879f2e061e2768187862e061e3d881879f16061e4568187926e061e5ae8187967e061e76881878cca061e329818785e2061e38881878742061e393818787e23e4a03bc13700ef031c03bc48f00ef1e6c03bc5d500ef2cbc03bc10900ef2fd403bcbdf00ef2cd403bc0bd00ef1e6403bca0b00ef201403bc2ad00ef002c03bcac900ef11f403bca4d00ef04cc03bc5d700ef2d0403bc18700ef07bc03bc22700ef205c03bca8f00ef23ac03bc14d00ef059403bc23300ef282403bc077046f03bc11bc213046f033c11bc367046f0eac1414233826e08ce4b981e483df2cdc0f7c2bb03df08cc0f7c5f703df06f4419417d870a05f609b817d901e05f6063817d963205f64c6817d8f6a05f63d7817d90ea05f6186817d8d2605f6245817d85be05f659b817d907205f608e817d8ae205f610a817d965e05f61cb817d817a05f621b817d84f605f613e817d8f9205f62d7817d8b6205f20c7c137031f05640c7c2eb031f111c1024131826e04c616e813185be04c658c8131841e04c659b8131842a04c63da813185f204c61018131851604c60c78131817604c611f813183de04c641c81318ee204c63b4813188ba04c20f7c81b026d063e09b818f841e063e16f818f9632063e16e818f84be063e3da818f85f2063e145818f851a07ba098c13702630b74098c2df0263083c098cb3702630854098c0bd026308f4098c23702632cbc098c37102631834098c5d502632b34098c79b0263063c098c4c50263082c098c11d026314b4098c23502631764098c097026313bc098c24b02610a3610a828d928e0a36175828d84160a36597828d959a1832145c385051704dc145cb190517083c145c215051704cc145c45f041507be00381ef83de0a2e488828b826e0a2e1c2828b967e0a2e107828b966e0a2e185828b950a0a2e58c828b85be0a2e10a828b954a0a2e105828b949e0a2e58c828b800e0a2e1e4828b870a0a2e09b828b86160a2e16f828b841e0a2e10a828b88be0a2e270828b943613d213ec18b0cc509ee0c0827b842208e20c7cb19031d09e65978279966609e630682798baa0a2a136c42504db291c136c97103b903ee07d8b4884b3072412cc1130d9508ce527863084574024115c007201508662a18640805300a459741c1966607060ac81c18ade070623c83128367252c59a41a7826e069e70381a78aea381206fc0df057105e609e81798cf605e670b81798e6a05e63a981798eea05e618181799b4a05e61e381799c2605e639581798e9a05e63af817988a205e600981798e7605e639e81798d4205e61de81798a1205e66b881799b0e05e66d08179968a05e670781798e2605e616b8179920205e61f781799d8e05e60ef817996aa05e645181798dae05e60f883fa82e709940b9c6a910b9057e17f819e827f2c7c2a3413d870a39fa09bc385167104ce52780c682132c3c2a340f98b3e0a6a05bcaa50c8d01ee356863080db089c0e0404d87ee1dd2024c68700932884024ce1700931cd4024c7390093387c024ce13009312f4024c3c7009335c435c404585a60dea015c78f15c500a61578b24804b103403e40079536001e59980078366001e0bc80079686001e58c8007870a001e59c8007809a001e0ac8007800e009605d8025804a00a629b8029805200ae2d4802b97a200ae2a8802b8ac600ae597802b863a00ae475802b872e00ae132802b929e00ae52e802b967e00ae002802b896a00ae09f802b80ae00ae465802b8afe00ae19d802b883a00ae053802b867200ae0af802b966e00ae18c802b870200ae15c802b85a60b12014c1b300530094014c5370053001c014c0bb005305e4014cb4300532c64014c38500532ce4014c04d00530564014c4d100530114014cb2f0053062c014c07b0053294c014c91300531204014c85d00532d04014c39700532834014c321005300a4015c56d005715cc015c3d3005703ac015c9d3005714bc015c2f900572014015c0df005701b4015c05d057100a60d9802982f200a65a18029963200a61c28029967200a6026802982b200a603d802994a600a642e8029872e00a64898029941a00a60038029817600a601280298a6e00a62688029886e00a60228029965e00a64e58029809200a62698029890200a65a08029864200a634d802982ce00a60c58029816e00a646a802980ba00a6014802b8a5600ae17c802b8f6a00ae2b5802b966600ae402802b874a00ae338802b966e00ae081802b84f600ae552802b80b200ae136802b95262b8a014c173005300a4015c8250205)) (q (ReplayFast.packedGroup 6 0x2b24093c94d024f20dc093c7fb024f002c093c2bb024f29d4093c3e3024f227c093cb0b024f0364093c86b024f0d9c26a40d584ca035601380d59626035652d80d58d52035647580d581c203560ac80d581aa049e1c289e281ab04dc06ac71d01ab219c06acb3701ab2a9406acb0d01ab002c06ac2bb01ab29d446340839692020e04180bf82b202fe5a480bf87a602fe2bd80bf814202fe05380bf876e02fe2ca85c081070ae4041c41f017d009e09b8027804e020e04180d5966e035655280d580da219a05fc3dd017d020e09b868480eb2d0403ac5d500eb2cbc03ac5c100eb029c03ac54d00eb19dc03ac4a508ed009e528802780ea009e01380839692020e2ad8083891e020e25b857c804f04f4013c075004f156c013c221004f089c013c1f1004f22bc013c509004f11a4013c563004f17cc013c1c5004f13cc013c02701070bfc041c127010718c4041ce4701072754041c0030107233c041ca5101072d24041c6bf0107004c041c48f010735fc041c80d0107361c041cccf0107369c041c08301ab1fec06ac32f01ab28e406ace1901ab384c06ace1f01ab199c06acb5701ab1d7406ac73901ab1cac06ace0f01ab1cf406ac75301ab1d3406ac71301ab1dd406ac75f01ab0b5c06ac6a101ab240406ac57b01ab0f1406ac1c901ab0f7406ac2b901ab0f9406ac13701ab08ac06ac22901ab089c06ac4cf01ab175c06acb4101ab158c06ac22101ab18c406acb3701ab11a406acb2f01ab294406acb4901ab2d0c06acf8b01ab25d406ac53301ab0e6c06ac49501ab3f8406ac7b101ab07fc06ad01f01ab2c4c06ac1e501ab22b406acaf705d101d64068075870a01d609b807588d201d61148075844e01d626780758bae01d65a08075965e01d6001807594a201d65a48075891e01d60e4807580ea035644080d582ca03561f280d5871603562a680d58b82035618380d582de035638380d58a36091a03ac13d00eb08ac03ac6bf00eb004c03ac56300eb088403ac22700eb18c403ace4700eb07c403ac8af00eb142403ac46900eb17cc03ac1c500eb13cc03ac02700eb0bfc03ac12700eb08a403ac9d500eb333c03ac32f00eb362403acda700eb28e403acb3700eb020c03ace1900eb1d7403ac73d00eb384c03ac73900eb1d4c03ac77500eb1a8403aca5100eb2cbc03ac23300eb08dc03acb4900eb1c7403ac7fb00eb387c03ac72b00eb1d3403ac75f00eb114403ac00100eb123c03aca3300eb242c03aced100eb133c03ac5d700eb2d0403aca0100eb3f8403ad01f00eb3c1403ac4f900eb06fc03ac8cf00eb2d0c03acf8b00eb25d403acb1300eb0ac403ac5ef00eb04b403ac93b00eb08c403ac23d00eb062403ac64700eb11f403ac78d00eb06d403acd9900eb36c403ac0d500eb01d40b9c173047f1ec411fc8a70649035609b80d581aa08fe3b0823f8c1e08fe458823f8a9608fe51f886a831308ac0c4c13d0313387c0c4c72b03131d340c4c75f03133b140c4cedf03133bf40c4cfe10313407c0c4cccf03131afc0c4c48f03132bc40c4c2e9031322b40c4cdb103131ec40c4c3b3031301d40c4cd7f03130624040423d8bea08f62ff823d8f1e08f63d4823d8eaa08f63a4823d8b0e08f64648608846f08a411bc227046f133c11bc5d7046f2d0411bcb49046f2c4411bc237047b099411ec3e5086508de1c28237826e08de5888237942a08de2bc8237969208de2478237911a08de57e8237940208de29182378f5e08de1b5823792de0c1a119c2290467089c119c4cf0467175c119cb410467158c119c221046718c4119cb37046711a4119cb2f03ff29440ffcb4903ff000c0ffc48f03ff13c40ffc1c903ff17340ffc4c1057102ae09b80ab82ca02ae4c880aa83df04f444e41d5927a075652e81d5898607fa0c3c1d50bc1042e0858187906a061e09b8866821714a4085c15902172ccc085c79b0a61042659981098a621e6a03fc13700ff056403fcb3700ff2a9403fc0c700ff2fd403fcb3300ff041403fc7ed00ff0d3c03fca1f00ff2d0403fcf0500ff165403fc5d900ff042403fc13300ff01fc085c7b5021711e4085c857021720d4085c2dd0c29042609e8109845604266678109818e0426084810b966a042e175810b92ea042e35f810b8026042e722810b9b32042e247810b9b62042e33d810b9c2e042e3ae810b8e7a042e59b810b8c52042e457810b8a12042e526810b938a042e09d810b9b4a042e1e3810b9c26042e39c810b8ea6042e3ba810b8d42042e6b8810b9fc2042e599810b817a042e552810b8266042e80f810b800e042e0b3810b8e2e042e221810b84a6042e467810b88ba042e1bf810b842a042e70f810b8ea2042e3a7810b930e042e419810b93aa042e395810b9afe042e429810b8bee042e060810b8e9a042e6c3810b9156042e32c810b8ebe042e193810b9d8a042e344810b88a2042e480810b83b6042e1d7810b8002042e77e810b8776042e47e810b8dae042e087810b9df2042e5b2810b8f4a042e0c3810b9f16042e59e810b9f2a042e010810b862e042e1a6810b91d2042e056810a830f04dc0c3c937030f00b40c3c3b9167d01fe09b807f827a01fe115807f8b2a01fe667807f8bb201fe2cc807f92ea01fe063807f8d7e01fe009807f9c8a01fe6cc807f821201fe5fa807f891e01fe6d8807f8cf6) (q (ReplayFast.packedGroup 6 0x2d0c07fcb1311d501d65538ada80df2d0c037c055024d0066599801994b200661c28019826e00660a0801982de006638e801994a200665a48019891e00663548019911a006625a8019967e006625b801995fa00662bd8019804e006603a801984ee0066165801985be006646a80198612006623c801982d600661038019840200660f08019801600660e48019803201be03780ff8f3603fe23d80ff884e03fe28080ff83da03fe59b80ff8ec203fe2ef80ff8b2e03fe2e680fe82830e140a0c13702832b240a0c307028305042dd416f94b205be1c2816f826e05be38e816f94a205be5a4816f891e05be354816f911a05be25a816f967e05be25b816f895e05be57e816f8af605be013816f84ee05be165816f91aa05be03a816f85be05be184816f88f205be103816f840205be288816f8a3605be0f0816f901a05be005816f839205be00c816f80de05be3cd816f884e05be280816f80d605be0f6816f8ec205be26d816f8bbe05be07f816f8f8605be1aa85cc80eb0e1403ac13700eb294403acb4900eb009c03ac27700eb1c7403ac48f00eb1aa403ac88d00eb12d403acb3f00eb12dc03ac57b00eb156c03acafd00eb0c1c03ac6a500eb081c03ac20100eb146c03ac54900eb002c03ac7f500eb006403ac07502df16ec0b7c79b02df109c0b7c50102df17840b7cacf02df1dac0b7c76102df074c0b7c1b102df183c0fa4075891e01d20a0c48f02831aa40a0ca51028322340a0c57b028301bc59940d58baa050203ac13700eb1aa403ac57500eb263403ac88d00eb15ec037c38500df175c037cb4100df1754037cb2f00df1aa4037c38b00df2034037c5c100df09c4037c0cf00df0c24037c51b00e9011609b804580de011659f804581ca011659b80458e3a011634980458f6a011606a8045808a05be5a1816f88d205be597816f94b605be568816f8a9205be096816f968205be0ff80e081cb0354072c06f01cb2cfc072ca5b01cb2b44072c0e502df2d0c0b7c16902df04b4093c9730a9d039609b80e582ca03961c280e5804e03963b480e58e3a039607281278612049e56a815481cb04dc072c02701cb1eec072c2770a2903560ac80d581ca035606a8b3681cb0e144f140d581aa039613b802681ab1f5406ac0d501cb2b2c27a40d5826e035604b80d582b2035638e80d585be035623c80d5895a035629480d590662faa050c96d0d5d01be528806f891e242a01ec2751c3d009e03980279686009e354802782de009e093802782b2009e0398027804e00f65a1803d807a01be0378b3e807b04dc01ec71d007b123c01eca51007b260c01ecb43007b296c01ecb49007b223401ec57b007b2bf401ec4af007b203401ec0d5007b2cbc01ec657007b08b401ec033007b2d0401ec6d1007b039401ec7d5007b1fec01ec761007b104c01ec407007b028401ec639007b173c01ec97b007b0ae401ec825007b132c01ec03d02e70a0c0b9c2df02e70b4c0b9c81b02e7093c0b9ca29107105be09b816f824e05be0ac86a4824f01cc093cb43024f1aa4093c073024f04dc093c48f024f2944093c57b024f2d0c093c165024f11a4093cb2f024f0354093c479024f09c4093c80d0b81035609b80d5870a035652880d5891e03565a180d582ca03562bd80d58dea035640680d58b82035613880d5819e035618480d58a42035633780d588da035621f847e80e7296c039c02700e72944039c48f00e72c4c039c0e100e701cc06ac12701ab242c06acb3f01ab002c2cf407382e601ce013807394a201ce52d807380e6035606a816f891e05be4c1816f969205be485816f8af605be57e816f967e05be2ad816f826e05be2ca816f8b3205be2ec816f82b205be38e816f81c205be589816f801605be286816f857605be2cf816f8cde05be5a0816f82de06264a68189852e06261f181898ec2062606c87c282df1c740b7c16f031307040c4c19503130a5c0c4ca3f031328f40c4cb2f0313192c3b04173804e05ce528817394b605ce039817381aa05ce247817381c205ce589817382e606260ac81898b2a062648581898af6062659f81898ab606260058189857606262cf81898fea06265858189959206265658189832a06261588189965e06261f1818981b217020b9c48f02e729440b9ca5b02e703840b9cb1302e7049c0b9c90b02e72cfc0b9c00b0b3d035652d80d581c2035658980d594a2035624780d581aa05ce0938173921605ce59f81738016167a093c1e5026d035609b80d582b21a92039c13700e7009c039ca5b00e72c4c039c26500e71aa4039c8eb00e70564039c6a500e72944039c02700e7296c039c6a900e70994039cb1300e7123c039c8eb00e7242c039cb3f00e70b24039cb4900e70384039c2c700e72d04039c87900e71664039c5d900e71c74039c0d500e715a4039c073024f05bc093c9ed024d05be15f816f856e1e62093c385024f04dc093c159024f1c74093c297024f28fc093c195024f0c4c093cb2f024f15bc093c307024f192c093c2030ec101ce16480738e3a01ce5288073969201ce5058073929a01ce1c88073906e01ce14b8073947e01ce3b080738fc601ce3078073969e01ce2a58073835601ca06ac13701ab294406ac02701ab296c06ac48f01ab099406acb1301ab242c06acb3f01ab038406acb4901ab0354093ca0b024f) (ReplayFast.packedGroup 6 0x23642e808d872e02360fd808d83ba02360da808d85de023625c808d911a0236046840584260ae2150c15d05430bac150cb3505431b1447241b9966a06e636281b98bd606e659a81b98d8a06e601581b982ce06e63cd81b98baa06e61568b2e82bb0a840aec2f902bb0f540aec2df02bb00ac0aec15d037306e4202c167080b1e64202c79b080b2b3435541b985be06e659a81b98d8a06e60dc898682bb0b7c0aecb3502bb1b140aec15d080b06e44c3415d966a0576362815d854205760b3815d82aa0576566815d8c26057641c815d82ba2cba150c3070543159c150c2df05432ccc150c80d05432cd4150c6c505431014150c2a10823184c208cb2f08232d8c208c43708232a94208c21510710a8659a82a18542104621b841196c610463098b2e880b2034202cb35080b1b14202c307080b0b7c202c257080b06e4202c2a1080b101441c43ff8baa0ffe394879a80572ccc015c7e1005700ac1ffc8170d8900ae3da802b860e00ae2b3802b85be00ae1ff802b8fc200ae202802b80561046151841187a6104641c84118372104610a8411886e10465b184118c262cba015cb4300572c4c015c02b0c9910161a5830687ff1ed41ffc30707ff2b2c1ffc56707ff184c1ffcb2f07ff066c1ffc80d1669066e16f819b8fce066e1ae819b9072066e150819a854709a4151c2a308550ff659b83fd8eca0ff6429883887f720fc5a043f98bb60ce21fbc3f707f3203459a43f78b5e0fde59983f787ee0fe60e183f987f20fee03883fb8c6e0fee03383fb8ce60fee40b821887f314c41fcc1590c5d0b9e34482e687ef0fdc1fccb3307f311f41fcc5af07f3070c1fcc42f07f30c4c1fcc77107f320341fcc16707f3110c1fcc25707f30b441fcc2110ce5066e0cd825687ef0e1459b439f85ba0e7e146839e870b139c1c2cb41070b09a4599437389720dce4fa837386e62cfa019c165006504de1dd833e80b7016c09b422b870a1b3a034c22b00d10816102813687e71b0409b43f18a2604da194c385065100861158020802b0e1400a43e980b604da077c0ef026d01e61c2807887cb16ec09b43e38d2604da1eec38513c50f661c289e287ab0e144f143d38aea04da169c2d3026d0c261c28308879f04dc1e7c3850d010f2e1c286908123024409b43c98d0a04da186c385061906660cc813686f70dec09b43c589ee04da1dec473026d0ee6208813683cb079409b438d871a04da09ec137027b0e1422f4063827a018a0e6c1cd026d0ece2708136876313ec09b43ab887604da05ac0b5026d0bb61c282ec83cf0e140f3436386c604da092c385024903b60768136838f04f40e34185827a06121d4c38513c50e8e09e8900874304f41d9402d805a04da090c22b02410e76286813687370e144f1439994c204da1c8c38509b10e0e1c28b688703219c09b403b807604da049c093026d0dfe43a813685e70bcc09b4379875604da16fc2df026d0c2e1c2830a86ef04f41ff4375870a122a1b4c38502490d561c288608697206c09b4345845622b219fc13d0dad0cee1c284fe86731b4409b43378c0a04da19ac5f1026d0cbe2cd8136864b0e142f443218a7204da18ec38509150c661ce813685c30b8409b42d585aa04da103c207026d0806100813682c3058409b414f829e04da0b2c165026d0c5e169813685f30be409b42dd85ba04da188c38506110c1e1c2830c86030e1443042eb870a0c2a101c203026d0b9e09e82e79d8a0b9e76f82e79d820b9e76d82e79df20b9e00982e783620b9e3e582e79afe0b9e02482e7875e0b9e0b982e787760b9e22882e783be0b9e36b82e79dfa0b9e38882e6858f1494597426984d20b1e59a82c78bae0b1e50f86d884d3203c134c38504d304dc134c9e304d30594134c38504d309a4163c9e3058f0564163c00b058f175c163c623058f0b8c163cb51167d09a61c2826993c609a60ac82698e3a09a62eb8269858e09a634b82698caa09a623482698c4609a65978269870a09a609b8269801609a62618269859e09a64f1826982b209a6349826985a609a616c8269849609a616d82698b7e09a61718269967e09a602b8269824e09a6412826984d20bae2c682eb807e0bae4178b5285c72d0c171c59f09010b6e13282db847a0b6e2408b3e85b30dcc16cc88d05b32cfc16cc26509010b1e0b2813683ef07dc3fa42c58ba2208a160c1370583080c34942b7870a122a158c27d05790abe10682af844e0abe5a182af920e0abe58d899a800f001c44142a98ab22d2214ec3d916910a6e1e98b48851f0f2c5a4428d8aaa2d22145c4a71691097e25b8b48849714d45a4424787ba2d2211fc3d5169108f61f48b48846f12bc5a442358f6a197a119c4b31669085e10b8b34834306842fc422f80161862116c1c306e908665198b4883ff1fec59a41f58ff62cd20f8c41f043103e607c8b42805f08bc01741a183422cca0ebc5d503ad07864068b3483a7155c11a41478256051a0e0c7190381056e115815a838308ac38a41bf827a06fe1fc873c836704f40d9c75d0e7906c609e81b18e761cf20d5c5070a1106264578508809b04f40264173827a299a0b7c13d079d05ae09e8b4680472c7c011c48f004505a617a81698366170a0a0cb330283175c1f940f981f2050658d8168824f02ec093cbd10205036e06580db8c02036e06d85e281ff))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c007c04d001f1a84007c063001f07bc007c00f01933bb4064c3571dd502ce00280b38166032624780c9891a03261cc80c997ee2b62059c817016702cc064cb51111902ce40b823c81471a1c051c64313f900164068005902e001659a80058d8a001600280a3966e028e15580a381ee0f7204dc165070d02365a0808d86c22cba002c817000900ae3d7860c803f2d0c00fc1651269001640680058146001659a8005803e00162b380058f6a00160ac800585d600161c080058b2a0016002802b811a00ae1fb802b966600ae306802b8056026e11a809b8546026e597809b8ee2026e10a809b8166026e2dc809b954e026e262809b8a52026e189809b8e42026e221809b875a026e1ef809a8167007c059c56701671ed4059c0a301671834059cb2f01672ccc059cb3501670014059c08d01671024059c44b01670c4c059c0b30759028e2d980a3803e028e0ac80a3811a028e00280a39682028e20c80a38b2a028e2b280a38192028e1c580a38132028e59980a38056028e3c680a2803f007c5994157911a055e0a1884a81472d04051c3f701471774051c1dd01471744051c07101472cbc051c71f06f901c659a80718b5a0a8200fc7e1003f023400fc005003f220400fc005003f007c038c08d00e30f4c038c3f700e3184c038cb2f00e30324038c071014718bc051c5f30147048c051c47101472d04051cb3f01471154051c8f5014719dc051c14d01470774150407187ee01c604680718b7201c6002807187a601c605d807180e2028e31b80a384a2028e13e80a38302028e0ab80a387a6028e47a80a381460a820abc58902af0a2c15e40a3847e028e0f880a38af6028e5a080a384c2028e2a480a38f6a1b0a00fc08d003f0f4c00fc613003f2cbc00fc44b003f102400fc415003f2abc00fc01f0147028c0abc2cf05410326064815782ae05760ac839082af02340abc0c902af11d40abc0850c5d032659980c9810a032606481578aca055e282815787ee055e0468157800a055e04281578056055e06481578176055e1d681578aa6055e597815797a2055e59a815780e2055e0c0815782ba055e13e815782ae05d631b81758b8a05d62fb8175859e05d650f81758d4605d64b881758a6205d6361817587ee05d60ba81838b72060e303818388ca060e130857a82eb2cd40bac40902eb105415041579682055e20c8157908e055e1c581578c0e055e300815792e2055e0bb8157888205d2064c085019318bc064c00501930214064c02b01931784064c08d01930564064c53101930bac064c0c902af1e2c0abc17502af0f7c0abc37905dd032604280c982b2032629880c98ace032600280c9805603260f080c98ee203260c180c9811a03264b880c98c1a032639080c9875a032622180c9965e03261ef80c98136032620480b391ea272204dc02b0137078404dc0c9013702cc04dc5c90137056404dc52d0137001404dc08d01370fdc04dc5b90137055c04dc26501370d0c04dc28f01372cfc04dc9c90137187404dc10d013703c404dc9d10137026c42c41838b2a060e0028183811a060e1fb81839666060e0c181f7817607de5e881f78aa607de03881f78c6e07de1d681f7966a07de59781f780ce07de13e81f782ba07de14e81f783ee141214ec7b5053b14c414ec46b053b118c38741f7811a07de59981f7805607de41681f7904207de0c181f7817607de1d681f7800a07de18981f782ea07de0fb81fb87be0bba0fbc29903ef0a5c0fbc1f7056505d659981758ed225320aecb3302bb1ebc0aeca15062500165998005968600162ca8005811a00161fb800583f6001604280058baa00162eb8005965e00165a0800582ba00162648005800a05d63f08175901a05d614e8175822e05d618a817596a205d618d8175871205d62438175813a05d6297817586de05d60ba82a9829213aa14ecb43053b023414ec1fb053b175c14ec7e1053b00ac14ec80d053b1dc414ec765053b1da414ec085053b165414ec4c9053b001414ec5d5053b2cbc14ecb3f053b187414ec837053b002c14ec68d053b17cc14ec29d05530aec154c2cd05530724150c9c90543100c15c429d967e0a764a8829d8bae0a765a0829d8bfe0a76042829d811a0a76167829d8bce0a76431829d90b20a762e8829d872e0a76089829d890e0ae20aec08d02bb07ec0aec08502bb175c0aecb4302bb16540aecb4102bb13240aec00502bb17540aecb2f02bb07840aec80d02bb0a740aec15d05430ae4150c9c90543084c21b415d96860576046815d8b2a05761548304800b2d0c002c3f7000b1654002c00502bb24fc0ae429d83e20a7614e82a189262cfa0fdcb4303f71a340c141b996a21a7a0c1c5950c5d05760ee815d872e14ca046c7e1011b205c362402b901a00ae015808d87ee023659a808d8d8a02360ae808d85d602360ac808d83720236150808d82ce02363cc808d874e02363cd808d959a02362ea808d965e02360c1808d830202360c5808d96c6023621b808d842a0236419808d8a3a0236296808d8a320236293808d942a02360fd808d839202320fdc5d503f72cbc0fdc08503f72d040fdc6c503f72abc0fdc84703f70e2c0fdc67703f70db40fdc1dd03f7105c0fdc17703f70a2c15e408d807602362ea808d965e0236042808d8d8a02361fb808d9686023649f808d90ee) (ReplayFast.packedGroup 6 0x387c01ec4bd007b0c0c01ec02f007b333c01ec99f007b06ac01ecd71007b361c01ecda7007b072401ec219007b2ccc01ecdb1007b288401ec3c7007b142c01ece19007b03c401ece07007b044c01ece13007b012401ec1bf007b05d401ec03d022310dc088c2ab0223098c088c26b02230844088cb3702233914088c37b02230bac088c12f022315ec088c57d02232134088c62902230e54088c17302232d0c088cf8b02230564088c2b902230b6c088c52302230af4088c0c102230c3c088c15d02231a84088c97502232d04088cf0502233f84088c11102430174090c1ef0243407c090403d81e200f60ba803d8f6a00f6599803d86e200f670f803d81ee00f605d803d817a00f606a803d965e00f630b803d936200f625c803d8e0600f645a803d8afa00f6440803d8a6600f601e819786422d0a0bace1f02eb0c040bac30702eb09d40bac26302eb15ec0bac0f5086d03c63fd8e1e81b703c406dc0db167d03c6146843881b72ccc06dc2dd01b70bac06dc3f101b72d0c06dc32101b70bb406dc7b501b70a3406dce1f01b703dc06dc96701b7036c078c6c501e30dc4078c57d01e30ef4078c4b901e326c4078c61701e32cbc078c27b01e31b14078c57d01e32d0c078c32101e32134078c51101e30314078c58101e304a4078cb1310ed036e59980db81b603c6247807081b72ccc06dc2ed01b71ed406dc2dd01b70a3406dce1f01b703dc06dc37101b715f406dc54901b712e406dc51101b7148406dc51b01b726c406dc61701b72cbc06dc0cb01b7096406dc7e700e1032e06d80cb819603c607885e281ab2cbc06ac71f01a905760c4815d897a05766b8815d9b0e05766d0815d968a0576707815d88c20d6a091cb37024717dc091c63102470aec091c1b70a0903f64b680fd92e603f607080fd8c4e03f63c686b6816f0e2c05bc54d016d037e24480df851a037a05bc3f9168501c6246807197ee0fa2017c68d005f02cc017cb3f005f2ccc017c005005f0574017c175005f0bac017c159005f048c017c501005f17cc017c613005f0214017c19b005f00bc038c48d00e32b645fb402f965e00be5a0802f860e00be3da802f816600be30e802f891e00be3f3802f832e00be10c802f81fa00be156802f805e01c61088071842601c659b8071857a01c622a8071815e01c60048071906e01c64278071872e01c605b807191ea01c62a6807186da01c61a48070816f2cdc05bc005016f2d0c05b419b800a066e599819b82ea066e175819b82b2066e309819b965e066e280819b8bfe066e091819b9e0a066e5a0819b8be6066e183819b8f6a066e0ae819b8166066e768819b8c3a066e6d8819b9006066e70f819ba03e066e07b819b9afe066e50a819b8076066e505819b9436066e120819b8f1a066e7f0819b891a066e4e2819b9b32066e247819b8d7e066e3f3819b9592066e1ae819b8606066e33d819b8432066e07e819b855a066e009819b805e066e41c819b9b4a066e70b819b966e066e722819b8362066e0ec819b878e066e39a819b8c52066e22a819b9c26066e0b9819b8312066e395819b8d42066e6b8819b82d6066e6c3819b8336078625c81e1906e07860b281e18afa078616581e1968607867c581e1851a078615e81e18242078649981e192ea0dda0cdc84f0337218c0cdc1f90d4d05d60ae8175966605d6002817581ee05d618b8175869605d659b817587d205d6247817582ea066e1bc819b943e066e5a0819b83c2066e0ac819b8b2a066e2b3819b9686066e3da819b8716066e0cd81f7965e07de38f81f78baa07de0fd871a83372d0c0cdcb330337287c0cdca1b03370de40cdc7e70337123c0cdc31703372cdc0cdc34b03370b7c0cdc0f7033709540cdc19b03ef28240fbc4f503ef1e2c0fbc3df01dd078600281e187d2078624781e18a02078630981e18f1a07860cd8b2e82eb00140bac34b02eb2ccc0bac3e902eb060c0bacb4302eb0dd40bac00502eb060c0bacb4302eb123c0bac19702eb0984316415d96660576002815d88fa05760ae8175909a05d62728175968205d60918175893e05d60ac81758ace05d6175817584c2065a0aec47d02bb2ccc0aec00502bb05d40aecb4302bb16540aec65502bb2d040aec4df02bb05740f0c21103c3060c0f0c30703c3065c0f0c48d1625065e24781978fce08d20c1c34b0c8d05d623e8175966605d6002817587a605d60ba818382b2060e2b3818385d6060e09e81838a36060e1f48183891e060e0cb823482eb0f4c0bac47d02eb2ccc0bac00502eb048c0bac61302eb2d040bacb2f02eb137c0bac15d02eb08440bac18102eb095c0bac48f02eb12340bacad917ed057615e815d84320576247815d891a057656c8bf6820308dc080c4e5064503f611b832281ef03dc07ec203056d03de07b80fd8d8a03f624780fd891a03f65a18b1281ef080c07bc0f701fb0c745a140f7840603de1e580f784be03de4c180f7820203de18080f787d603de07e80f781ee0576299815d962605761cb815d863e05761b4815d954e2b6a07bc90b01ef2cfc07bc20301ef097c07bc3eb01ef040407bc3cb01ef151429940c9999e071a031c4f300c717b43d1404d8baa18d2007c1e3001f19ec007ce17001f004c007c189001f0124007c1bf001f0304007c2ff001f1a1c007cda5001f0f1c007ce13001f)) (q (ReplayFast.packedGroup 6 0x1b603a8b12801f0c1c007c0db001f00bc007c01d001f01ac007cb2f001f2ccc007c2eb001f0594007cb43001f0804007c0bd001f1344007c18b001f0604007c1ad001f059c007c7b5001f1524007cf05001f3e2c007c161001f053c007c159001f36c4007c437001f0954007d01f001f381c007cccf001f03dc007cd7f001f11f4007c03b001f286c007ca15001f282c007c48d001f0da4007c12d001f2714007c4e9001f3f84007c06d001f0ba4007c143001f25d4007c973001f0154007c345001f0af4007c4cf001f1ec4007c78d001f003c041c2ad038d003e1f3800f854e003e152800f9c8e003e673800f93aa003e0ae800e80db0074036c0f700db00bc036c06b00db2cbc036cb3300db286c036c0bd00db1344036c18100db062c036c03b00db1234036cac900db0da4036ca1500db11f4036c0db00db0bac036c16500db2d0c036c15900db0954036c0fb00db131c036c0c500db1644036c58f00db2cdc036c62500db037c036c41b00db14b4036c85d00db0e5c036c8fb00db2424036c52f00db12e4036c11b07cd01ae06d806b81ee01ae599806b86e201ae2ea806b80d601b65a1806d80da020e18380838642020e1c780838a02020e31180838076020e2ab8083825a0382036c0f700db00bc036c0db00db2ccc036c37100db01ac036cb4300db0074036c06d01071ed4041c2f30107259c041c43701070854041c083030501d603a836881070b7c041c03b01071e1c041c48d01070da4041cac9080101b607b806d81b601b6599806d86e201b62ea806d8c2e01b600e806d8f3601b6306806d823201b601d806d86f201b6246806d8ec201b625c806d93da01b6469806d813a01b623d806d8e160242035cb3300d7185c035c16500d7176c035c31d00d70bac035c8d300d71ed4035c60d00d70de43b0401d803a01ae597806b8e4a01ae2a8806b81b601ae30b806b87a601ae5a1806b8fce01ae07b806b966601ae06a806b88d201ae2ea806b911201ae0ac806b870201ae190806b8bb201ae179806b8bf601ae2f0806b8f6a01ae0d4806b8f3601ae0ca806b856a01ae0f6806b906e01ae15f806b878a01ae16e806b875201ae3b0806b82f601ae14c806b959a01ae514806b8d2a07ca00ec01d00d71f9c035c48d00d70f4c035cb4316250076054801d80da00761e9801d8fce007606d801d81ee0076078801d8f6a0076337801d966600765a0801d8bfa0076080801d83a20076035801d817e0076041801d87a600765a1801d864200761c0801d82b2007605e801d8792007609e801d8426007600e823882232a84088ca0b15c501ae0358111800604460e481ba80d72ccc035cb4300d72c4c035c12d00d725cc035c42100d70154035c4c300d725f4035c5ef00d71ed4035c59f00d715c4035c0e100d7208c035c21b00d722d4035c8b700d71d84035c1b500d70724035c79900d70ecc035cb7f00d706ec035c06b02230be40ce40f1966603c61e980f1968603c617980f181b603c658980f1825a03c64b980f1884203c618380f185be03c63f380f18fae03c61a580f1867603c64ff8ae2815302f4054c3ad166501b603680a981f602a62c180a98ff6037a036c06d01531f9c054cb3301532a9c02f406d81e201b6599806d805e01b61b8806d954e01b605e806d87a601b65a1806d8fce01b606d806d81ee01b6485806d8bfa01b6054806d84b601b610a806d829201b6004806d8b1201b62c5806d822201b659b806d801601b61fe806d82b201b61c0806d8bb201b6179806d858601b603681219072048626281218b3e04863b481218a3e04862948121906e0486090817587ca05d64b981758d2a05d616481758d6605d61448648829302f40a4c25b029303c40a4cb3302930dc40a4c5fd02930f4c0a4c175029305dc0a4c143029309ec15e41438516050e0a181498afa052616c814984ca05260a481979682065e0a6852e82ef08dc0bbc10102ef0b645a04175817a05d61e98175968605d6190817584f605d610c810784c2041e42682bc81530604054c18b015302a4083c219057902a607880a9966602a601780a986e202a62fe80a9954e02a605e80a987a602a65a180a981b602a62c480a98b1602a608880a982b202a61c080a9864202a6161801d8db6007659b801d84760076017801d817a00762e0801d820e0076123801d803a02a615c80a98fae02a605481758a7e1312090c00b024301b4090c59f02430aec090c2cd0243208c090c2b902432214090c83102432314090c76102430a44090c297056504462c581118016044659b8111822204861108121844e04862b18630822305dc088cb4302230b8c088c59f02232d04088c14d0223169c30040f1966603c655380f1817a03c61e980f1968603c606d80f18f6a03c63d780f1860e03c617980f185be03c60788111847204460c081118316044609081118b160446036811082432d0c090c15702430af4090c26502430a2c090c5450a6504465a181118016044617181118b3e04465a0811189ce04460a6860681e31ed4078c30701e30b7c078cb3301e30f4c078cb4301e30bcc078caa701e30854078c29f01e320e4078c78501e31f9431740df85ba037a06dc90b167d029e0538102807b036c01ec90b007b00f459f40db891e036e36280db80e22cca01ec0db007b03dc01ecd7f007b) (q (ReplayFast.packedGroup 6 0x16d402ec08900bb103402ec07d00bb047c33c4049900a0022021c0090087010c024c0c70093253c024cb33009309a4024c04900bb002c02eca5d00bb0e1402ec3c900a72d04029cb3f00a70e24029c5b100a7188c029c08500a71754029c5a5165d013e59f804f8712013e1b0804f965e013e2ea804f8b8e013e140804f838a13f2024c0090093203c024c0151665010e5478008807b259c01ec159061500c62a18031818610da017cb19005f2974017c2bb005f29b4003401d901e0022007c55b001f0b4c007c58d0749003659b800d96320036497800d844e01ea004c009001b123c006c6c5001b2ccc0384009807a00260178009999e002607b80099afe002600e80099c0e0026021800993aa00260e48009822600260d58009801a00267f080098012003e06f800f8c3e003e15c800f85d2003e268800f886e003e155800f825e003e123800f82ce003e108800f966e003e722800f84c2003e133800f8dea003e0ab800f8c52003e183800f871a003e6b3800f846e003e0f1800f8182003e3da800f9686003e7c5800f8cb2003e0d6800f82be003e599800f9b62003e4ba800f8d12003e193800f838e003e024800f85fa003e0d2800f875e003e1d1800f8f62003e0b9800f82de003e1dd800f87de003e763800f82b6003e228800f867e003e77e800f85e2003e2a4800f9682003e782800f9266262a004c90b0013002c004c00f00130074004c0db0013013c004c2df00130c5c004c03100130c04004c31d00130564004cb3300130dc4004c967001310dc004c06d00130024029c05d00d500c60278031862e00c659b8031801e00c600e803181b600c607b80318f6a00c6599803186e200c6029803180da00c621b8031846a00c60188083817a020e4b3808386f2020e2948083965e020e38d80838c2e020e49d876080db0864036c211020d013e10c804f801e013e00e804f81b6013e183804f85d6013e1c6804f8f6a013e0ac804f9686013e599804f86e2013e029804f9626013e4b3804f825a013e21b804f92e6013e124804f8422013e1588b2e801b013c006cb43001b2c6c006c0db001b0074006c00f001b0034036c26500db180c036c15900db0664599400d8dea0036027800d9686003658d800d8016003606d800d855e0036291800d860e0036179800d8676003616f800d8696003607c800d801a01b603d8b36809f0c74027c5231101010e021804f8c5a013e13a838c80872d0c021c0db0087010c027c083009f0c84027c2eb009f0c1c027c523009f0fcc55a4043813a010e597804381ee010e0178043803a010e0418043860e010e048804389a2010e0b38043886e010e03380438f6a010e0078043809e010e4c9804382ae010e02c804380da010e08180438086024e02980938572024e0f880938a922d02029c05d00a715245a0404f81ee013e06d804f803a013e041804f860e013e048804f89a2013e0b3804f9666013e04e804f965e013e007804f8f6a013e03a804f84fa013e21b804f842a013e033804f9686013e190804f84ca013e123804f8536013e16d804f809e014e0498b40809f2cdc027cb43009f14cc027c143009f2144027caa5009f0af4027c839009f0ff4027c4c5009f0024027c769009f013c029c83700a5027607b809d81b6027600e809d81060276183809d81220276268809d82ce0276599809d8f6a02765a1809d86420276007809d8c2e02762ea809d932602764d8809d848e027614d809d93e202764f6809d85b602765a0809d8d3a024e27882328123020c048c30701231ed4048c2eb0123036c048c0f7012302f4048c0f501232cbc048c8d30123185c048c9b101230dc459940839666020e13180838106024600e8091886e024605e8091965e02462ea80918176024606d809184ae02460b38091858e02465a080918c2e0246007809181ee02460ac80918a6202464d88091897202464f68091813a024630f809189e2024659b80918e361882041c01d0107098c041c967086d01d623e807583860c4a036c29b00db029c2bd406b966e01ae5a1806b968201ae47f806b943e01ae2a4806b8bae01ae217806b8a6201ae1bf806b8f5a01ae3d4806b87f601ae3b7806b8ed201ae049806b824601ae41b806b8a5a01ae20d806b8cda01ae2878b4e803718a400dc18900371ce400dc0490037385c00dcdb300370e5400d40538c1e26c2007c01d001f381c007c03d001f00bc007cccf001f03dc007cd7f001f01ac007cb2f001f02f4007c4d1001f10dc007cb33001f36c4007c181001f062c007c00f00a7020c029cb4300a73e2c029c1ad00a70244029c4bd00a70c0c029ca2100a7385c029c73500a701b4029c4bd00a70c0c029ca2100a7385c029c01300a706fc029c2df00a7407c029cccf00a70ba4029c07100a72c4c029c97500a70d14029c36900a701d4029c29f00a7286c029ca1500a7287c029cb3700a73914029c053015313a4054cfe101532d04054cf05015318a4054c17301530b44054c7b101530574054c1a501531a84054c2bd015324cc0f74091a03e02467038091855a02461a5809185ba024612e80918de6024617480919ace02467f0809192ea02461a28091838e1ec2041c00f01070074041c06b01072cbc041c0bd010710dc041c2610c5901b616e800f805e003e175800f82ca003e5a1800f801e) (ReplayFast.packedGroup 6 0x10e1c580438022010e59b80438612010e42b8043865e010e17d80439482010e1e1852a806f003401bcb43006f00dc021c7b502a100de0068037968600de0b28037871600de5998037802200de59b8037801200de0c98037806e010e0638043949a010e04b80438082010e23d8043918e010e03b80438baa010e4a680438a52010e597804388de010e419804383d2010e23e80439412010e07780438406215a020cb3300831fb42214037966e00de0c98037968600de0b28037871600de5998037800a00de2738037883200de0a88037871a00de04d80378fb600de0b8803785be00de1328037806e010600e8041809601062218041842a093a01bc36d006f177401bc0e7006f0cb43a2401d96660076042801d92e2007650d84ac801b0044006c037001b0024006cb19001b003400ec227003b083400ec225003b25cc00ec92f003b0b7c00ec30b003b05640f2400d8022003601b800d801a0076004801d96660076044801d966e0076005801d85760076020801d803a010e137804394aa010a020cbdf00110076008801d806e0076006801d80120076599801d80820076041801d8112007659b801d812e0076005801d8576007608e801d965e007605e801d84f6007658c801d81220076298801d86aa0076185801d8326007616f801d826200765a0801d9072007641a801d809600760a6801d89ce00761ae801d82120076042801d8a4e0076411801d8ba200762ee801d955e007643b801d803a14ca048cb3701230014048c00901232c64048c03701232ccc048c11d01232cbc048c0bd012309ec048c165012321dc048c53301230074048c3710123012c048c07901230854048caf509e900761cb801d966e0076002801d8012007658c801d806e0076599801d803a024604b8091845a02460488093886e024e247809380f2024e0be809395ea024e0c980938f36024e41a80939682024e04280938a4e024e41180938ba2024e2d885dc81232ccc048c03701230024048cb1901230854048c4f501232bd4048ca4f000d02260048089963202264f5808994d6022600380898016022652782ba81070024041cb3301070044041c00d01072c64041cb3701070564041c59901071764041c37f01070e0c041c35501070c2c041cbdf01070e04041c00b010704c4041c2bb0107012c041c08301132cbc044c5d50113171c044c60d0113074c044c2b5011312b4044c79b01131784044c4ef01131d94044c5610113209c044c60b0d4d020e00480839666020e00880838b2a020e58c8083806e020e5ef8083803a020e0ac808386aa020e18580838262020e0258083966e020e05e8083886e020e0858083891e020e03c80838ed2020e5358043929a0efa020c1330083002c15d400d801a01060088041966e01061108041845201065998041809a010659780418012010658c80418702010635b80418c4e010610580418f1a01061ae8ae2801b0044006cb37001b0884006c229001b1464006cb33001b054c006c037001b0024006cb19001b188c006c631001b0034020c1bd00830b7c020c8550083145c020c83300831da4020c77100831e24020c45d00830e34020c363008321dc020c203008325e4020caf500832bec020c54b0083001c020ca4d0083025c020c74100831d84020c19110d500de59b8037806e0106004804196660106005818e806f002401bc955006f253c01bcb3f006f2cdc01bc611006f251c01bc93d006f099401bcb33006f1a5c01bc11d006f121401bc631006f141401bcb41006f2cbc01bc085006f075c01bc389006f0d8401bc315006f015c01bc03700830604020c18b008312a4020c33d0083040c020c2bd00830514020c0a500830104021c4df00870dbc021c0cd00870d44021c2b900870284021c1f100872974021c0b90c8d004603d80118086004603580119666004603d80118092004600880839682020e0048083929e020e59f80838712020e3088083928e020e49e80839666020e58c80838016020e18b8083841e020e0c780838c36020e2428083965e020e1e180838652020e1af80838a9e020e0428083818e020e15680838b621692008c009002301ec008cb1900230c5c008c01101070c2c041c15910ed004603d801192e600465998011809200465a08011862e0046185801182b2004608e8011965e00460a68011801200465ef8011862e0046185801182c20046107801180120046599801180f6004602480119682004658c801180ba004600e80118022020e1568083818e020e00380838a86020e1c280838ab6020e3618083874a020e13f8083840201f620680b080f701ac5a1406d97be0022035c16507a9010e021803080bb2014004404984d2012650f86468063003c008c7e70023123c008cb3300230c5c008c03d0555003e004800f818e003e58c800f8092003e05a800f829e003e1f1800f840e003e100800f8792003e18b800f86f6003e107800f9666003e134800f9682003e1c2800f90ee003e4b9800f801e00460a68011967e00464fb8011803a00460038011806200462ad8011863200461d2801184fe0046008805d881a0176195805d8c0201761248b2e801f0f8c007c207001f0804007c20f001f0c5c007c269001f2d04007c385001f0024007c3db001f2f7c007c007001f156c007c00f00bb0e9402ec27f00bb)))) (q (q (ReplayFast.packedGroup 6 0x35fc018c1a5006305ac018c45100630004018c4d700633f84018ced1006310f4018cf8d0063407c018ca1f00630374018cf0500630344018c0c100631964018c6cd00631a24018c2d700630ebc018c3a300630fbc018cefd006323f4018c031009f08c4027c1af009f3b04027c1c1009f3b6c027c2f1009f3be4027c05d00931134024ce1f009304dc3884031811600c65998031801a00c62218031811200c60188049965e012608a804986ce03ba021c16500870034021c203064901060048041802201065998041942a010658e834e807b004401ecaa9007b002401ecb33007b282c33f4037968600de006803782ca00de49b8037965e00de1f08037966600de16e8037810e00de23c803781ba1882008c01100670024019c3d3006704fc5a14011801a004659b8011802200ce0f38b428047079c0064011966e0046599800f8012003e58f800f891a003e247800f801a003e16a800f807a0aaa006c009001b0034007caa7001f0044007cb19001f003c011c8170249003e004800f901e003e011800f8012003e008800f801e00ce49e8033928e00ce005803394ba00ce019803780ea00de4a78037966600de01b8041966e01061348041879201060298014806f00345524033801600ce59980338f6a00ce1bf8033860e00ce16f803387c6048a007c00d001f0044007cacb001f2a94007c00f166d00c640280088047008c018cb330063083c0254023801a008e5528b3680230034008c01100472a9459b401180d62d0a006c00b001b0044006cb33001b0034011c39500472cdc011c44500470024011c07b00470124011cb41004700c4011c265004724f4011c94f00472974011c3c900472cfc011c04f004712a4011c4b1010100460048011966600460068011872a004659b801180f6004658c80119b2e00466cc80118eda004622b8011891e004601180118a8200462748011849a00464a68ae2801b0024006cb33001b0034008cb43002301b4008c01100672d04019c165006714c4019cb0f0067287c019c54900672b8c019c48f06e1005e5878017943e2b6a008c00900232c3c008c00d00232d0c008c00900232ccc008c011002f059400bcb37002f005c019c1330067031c019ca4d006700cc01bc097006f00dc020ca6d0083120c020c5f70083002c020c041008720d4021c2bb0087215c021c7c7008725340aa4037802e00de0048037818e00de5268037802200de59b8037966600de0198037801a00de5a1803782ca00de01b80438716010e0218077960e01de585807785be01de42a807790ae01de0fe807788f201de1018077808201de0c98077811201de4638077895a01de597807788fa01de0da8077941203ba021c01700870024021c0c700872934021c48f00870ba4021d01f00870d14021c13300870034021cb4300872ccc021c01100870594021c03700870e2c021c3d30087069c021cf8d00872cdc021c62900870624021ce45008736c4021c1cd0087104c021c40700871fb4021c105008719fc021c9d500871e04021c43500872714021cfe100872374021c3b7008704ec021cf0500870f84021c3cd00871264021cda500870174021cb3f00873b44021c61f0087205c021c00300870f1c021ce1f0087333c021ce130087002c021c8f10087084c021c0c100871cac021c2bb0087094c021c15f00871964021c16b0087228c021c1cb00870c9c021cd7f00870e8c173403385d200ce00b8033a03e00ce0218344802f003400bcb43002f002400bcb33002f004400bc165002f0e2c00bc3d3002f2cdc00bc4e7002f106400bc7db002f14c400bc265002f002c00bc077002f064c00bc083002f005c019c13500672cbc019ca6d00671754019c71f006700cc048c5c7012309e425640178132005e00280179686005e50480178c8a005e00b833481132ccc044c5d501131c6c30640838b72020e08980ec80ef003403bcb4300ef002403bc16500ef1f6c03bc26500ef0e3403bc2df00ef106403bc38b00ef29ac03bc29300ef001c03bca4f039900de0068037968600de1c5803785d200de0048037961e00de03b8037868a00de80f8037883200de0368037867200de1c6803784ca00de16f8037806e020e53580838526020e0038083949e073203bc06d00ef003403bcb4300ef0e2c03bc3d300ef002403bc16500ef00dc03bca6b00ef010c03bc41900ef0e3403bc7db00ef05c403bc09900ef0e7403bc26500ef0f5c03bc43100ef0ae403bc1350225010e00880439c8a010e6d880438cf6010e2858043801a010e5a18043834e010e70b80438366010e59b80438c52010e0c4804387ea010e09d80439b4a010e1e380439c26010e39c804382e6010e35080439ae2010e126804384ee010e46780438012010e53580439f1a010e5998043808601de10180779afe01de6c380779b4201de5a280779c1e01de399807782d601de03b80839ef6020e0a580839616020e39180839fc2020e14a80839c3e020e3d880839d72020e1938083838e020e76280838746020e667808383b6020e05980839da2077a03bc00900ef04cc03bc00d00ef2d0c03bc38b00ef069c03bcf8d00ef004403bcdb100ef2ccc03bc1cd00ef104c03bc10500ef1e0403bcfe100ef1ec403bc05d00ef205c06440438012010e535804384e6010e13b8043801a010e5a1804382ca) (q (ReplayFast.packedGroup 6 0x1a3a00bc011002f008c00bc009002f2c7c00bc48d002f293c00bc031002f002c00bc00d002f0b7400bc01700432ccc010c159004311e4010c021005b00f4016c02d00830104024cb2f009300cc024c00f00932934024c3650093080c024c5d900931664024c34f009301fc024c1390093046c024c10d00931d2c024ca3d10d5010e00880438046010e0048043963e010e2468043949e010e01880438016010e006804385ba010e00b80439666010e0ac804388f2010e0108043807a010e01680438082010e5978043817a010e0198043902e010e0078043949a010e2ec80438b32010e1a7804380fe010e04b80438272010e172804380b2010e06c84ba80832ccc020c04d0083088c020c89f011100f6010803d9da200f67bd803d801200f6402803d9c3e00f6019803d9c0e00f6008803d8c5200f60c4803d902e00f6667803d93aa00f6060803d82be00f617f803d814600f66d3803d876a00f6709803d8e5600f6011803d963e00f6246803d949e00f6006803d85ba00f6599803d801e00f6722803d82d600f66d8803d864e00f61d1803d87de00f6510803d9c2e00f639a803d82e600f6228803d9dfa00f61ca803d949a00f63f6803d938a00f632c803d86ca00f6101803d9afe00f6344803d875e00f61dd803d867e00f6087803d9df200f6205803d8bb200f62cc803d802e00f6009803d836200f6350803d800200f626b803d9fc200f6005803d806200f680f803d9f1600f6595803d926200f647d803d838200f61a7803d85e200f608d803d889a00f603f803d8e2200f6597803d91460132010cf7b00430024010c02300432c7c010c48d0043293c010c03300430034010c80500430b74010cb330043003c010ce07004336c4010c011004318a4010c1890043205c010cccf00432754010c0c10043057c010ce1f00430c9c010c3a300433914010c39500432934010c7ed00432714010c65900430d94010c203004335fc010c68900430ebc010c3bb00430cfc010c10f0043081c010c15900430f3c010c5d900431664010c01700430bfc010c0a30043369c010c3b50043384c010c72b004305ac010ca210043385c010c735004305cc010c4510043004c010c1b100431a84010c3ef004300c4010c48f0043407c010c1eb004300f4010cf8b00432cac010c185004323fc010c8fb004322e4010cb4100433c14010c34f00430084020c11b00833bb4020ceeb008301fc020c34700830d4c020c0d50083193c020c0bb122100f6004803d801600f640b803d926e00f6597803d809a00f65b9803d859e010a00bc009002f201400bce1f002f00cc00bce07002f004400bc629002f062400bc817002f333c00bc9d5002f030400bc15f002f0bfc00bc0a3002f369c00bc3b5002f384c00bc72b002f008c00bcb1f002f123400bca4f002f003400bc2dd002f2ccc00bc00f002f391400bc16b002f36c400bc327002f0e8c00bc3ef002f288400bce17002f1cd400bc173002f114400bcefd002f004c00bc1b1002f1a8400bca4d002f1fb400bc9c5002f196400bcec7002f0e5400bc4d7002f3f8400bc00b002f123c00bd01f002f2cfc00bced3002f00f400bc159002f0d9400bc479002f080c00bc207002f35fc00bc689002f0ebc00bc3bb002f0cfc00bc10f002f3be400bc40b002f00dc00bcf7b002f07ac00bc041002f28b400bc1c1002f2a9400bc01700930bc4024cb4100930124027c711009f1134027cf8b009f24dc027c043009f2cbc027c2cf009901267828049968201260068049879e012659f804988a201261f7804989ae01267f080498012012640b80499d72012675b8049866201261998049808601267c58049804201260348049930a012630f804981a62442021c0090087205c021c00d00870f84021c1630087021c021c61f0087132c021c54d127101060878041800201065998041801201060058041902e01060068041811e01065aa80418e2201067c58041926e01065978041809a01064558088807b002401ec033007b004401ec023007b2c7c01ec48d007b293c01ec00d007b2ccc01ec00f007b079401bcaa5006f0d3c01bcaff01f900c65ef800880470024011c81700470024011cb0f00472d0c011c16500470034011c02300631ed419240239686008e0048023801a008e0088023804600c67228031806600c67038031802600c60208031966600c61ca80319b6200c633d80319c2e00c60d980318c5200c60c48031807a00c62468031949a00c64e28031827600c66d28031878e00c670980318e7200c60b980318d4200c626b80319fc200c601b8031967e00c67688031999e00c621e80319f1a00c680f8031808600c66bf8031834a00c60b5803188a200c6000803180620126057804993aa012615f80498182012611880498cb2012636680499d8a0126344804985ae012676f8049875e01261d180499dfa01260d780499d8201260e080499db6012617880499df2012602e804988160122018cb4300630024018c00d00630044018c02300633914018c0330063381c018c01300630594018c04100632ccc018c395006336c4018c67b0063385c018c1b3006318a4018c189006300f4018c48d00632934018c9c5006304ec018cda500630f1c018ce1300631ce4018c17300631a84018cccf006300dc018cb3f006327dc018c0430063) (ReplayFast.packedGroup 6 0x12018c563000900b62a880048057001c7094029800e385a012c71d0009008e3e08004803b203400240178ff6001200ac80f0009003e5ec8004801b0034007cb37001f080c007c317060d0036002800d80060036599800d8e3a0036101800d801a003e361800f8602003e0ac800f82ca003e5a1800f801e00561e2801589ce005600b801584be005600a801d8b7e0076138801d803a008e59f802386c2008e03080238756008e5978023824e008e3d780238baa008e33a863a803b080c00ec301003b059400ec00f003b008400ecb43003b002c00ec59f003900860028021800600862b1849a803b003400ec203003b1b0c00ec301003b059400ec00f003b2d0c00ec3c5003b139c00ec017003b097c00ec359003b056429940178006263200ac203002b0c0400ac6c3002b059400ac00f002b099400acb43002b003400ac3c5002b139c00ac159002b097c00ac23d002b2cfc00ac3590a65003e002800f8406003e180800f82b2003e006800f891e003e528800f801e005612f80159306005659f801584ca00565a18015893a14ca009c24b0027091c0b6400f801e0012008c00303fd003e247800f94a2103a006c203001b0034007c2b716850036101800d856e003619b800d800a0036599800d9682003632a800d8ca200362eb800d8c460036160800d966e0036281800d861a0036006800f85b6003e171800f824e003e59f800f84e22aea006c005001b000c006c5d7001b140c006c655001b1c74006c5a9001b188c006c1d511dd0026009800780063812002cb3500070044001cb430007003c001c00d00070024001c8050007002c001c2dd00072ccc001c01d0007001c001c93d0007253c001c94700072974001cb3f0007000c002c015000b150c002c005002f2cdc00bc585002f09a400bc20f002f0bdc00bc22f002f2d0400bc5b5002f103400bc389002f03cc00bc4a1065100160078005802a00162a18005801200160088005968600160038005929e001659f8005928e001649e800584ca001600e8005801a0016002801785ba005e19080178772005e59980178016005e1038017802e00863088021809a008634b8021890a008659780219682008602b8021820600860128824802b002400ac011002b2d0c00ac007002b253c00acb3f002b251c00ac93d002b007400ac00d002b0b7400ac321002b2ccc00ac00b002b0054010c61100430134010c96700430814010c69700432cbc010c0850043015c0104015801200565998015901e005600a8b36800f0034003c011000f2d0c003c009000f0b74003c321000f001c011cb1f10b9001e1cb8007803a001e0068007801e001e00880079686001e004800785ba001e19080078772001e59980078f6a001e4078007800e008e29180239652008e4898023948e008e59f8023804600a61b88029822600a61368029805600a61e88028800f0e5c0034023801e008e00680238022008e5a180238012008e16e80238642008e5ef802390ee008e09a8af6803b003400ec00f003b0ee400ecb33003b1ed400ec075003b139c00ec4dd003b138c00ec385003b012c00ecb41003b2cdc00ec211003b11040c94007801a001e00780078022001e5a1800785ba001e19080078772001e59980078f6a001e4b38007800e007600e802380ea008e2d78370800f0034003c00f000f0044003cb43000f0024003c2dd000f0c84003c3b9000f2ccc003c967000f2c7c003c1e5000f1ed4003c80f000f2f7c003c023000f00b4003c4d1000f10dc003c067000f131c003c27d000f2cbc003c11d000f1834003c243000f2b54003402d802200b65a1802d801200b658f802d801a00b6007802d800a00b616e802d864200b60f2802d97be00b603c8af680470034011c00f00470044011cb4300470024011c2dd00470c84011cb330047259c011c80f00472cdc011c0150047085c011c54100c90076006801d801e0076297801d804600762c2801d803a2cda011c01100472d0c011c00900472c7c011c00d0047003c011c2dd00470c84011c1e500470ee4011cb3300471ed4011c80f00472f7c011c1290047156c011c55f004704d4011c3710047044c011c549004706ec5a0401d801a0076007801d801200761dc801d966600763da801d900a0076407801d8b0200762c1801d8b4600762d3801d86e20076268801d886e00762a4801d825600760a3801d80ce007615e801d85a200762ae801d8112007600e802387820ec2010cb2f00432d04010c01100432d0c010c00f00430014010c00900430994010c94f0043040c010c1f100432cfc010c38900430c54010c1dd004311241a04017801a005e100801785c20c32008c00d07e1003e004800f961e003e004800f891a003e547800f8012003e011800f963e003e246800f94fe003e011800f8022003e0078017966605fa007c009001f00cc007c011001f0034007c023001f2c7c007c48d001f293c007cb33001f003c00bc0170043079401b40178012005e01980178022005e0118017963e005e2468017949e005e00680179666005e0078017806e005e00680178012005e16e80179666005e0ac801788f2005e00880178046005e58f80178fda005e2468017949e005e0198017801e005e0058017949a005e02180178bee005e15d8017802e008604b8021857e008605780218f8e))) (q (ReplayFast.packedGroup 6 0x1a007c09b1685001e0008007967e001e00a8007847a001e019800780f2001e5a88007801e001e5998007800e00460ac80118022006e5a0801b807614c2008cb3300230004008cb3f00232d44008c23d002300cc008c4e7002306e4008c3610023111c0c340078002001e10680078066001e32a8007823a0232000c001000f0564003c165000f001c008cb4300232c4c008c03d002301bc09640099682002603e8824800f0004003c159000f0594003cb43000f0034003c021000f2a94003c055000f2c4c003c59f000f21dc003c571000f17bc003c8eb000f2b8c003c973000f25f4003c033000f208c003c047000f01ec003c8b5000f22dc003cb33000f06d4003c78f0ec1000600e8001802a000600080079666001e0128007800e002603f8009801200463ed8011968200462a4853080130014004c07f00132ccc004c01b00130084004caa500130f64004c00b00132c4c004c7c90013167c004cae300130444004cb410013286c004c38b00131064004c477001325fc004c1e5001300d41c04007800a001e5998007954a001e00680078002001e00d800780be001e7f080078022001e70f80079afe001e31480078312001e3438007999e001e4ea80078182001e17f8007833e001e6d38007876a001e0158007800e00261ec80099c8a00260b98009872a00266d8800980ee0026040800982de0026228800985ae00261d1800987de002677e80099d8e00261748009968600267c5800992ea002658980098f9200265718009822200265a080099e0a002650d8009938a002647e80098cb2002603580098d1200261d7800980ae002619f8009821e002677c80098012009e0198027812a009e03c8027965e009e0218027929a009e46780278462009e3d880278e22009e0ad802785e2009e22680278ef6009e7688027869a02b2004c00500132ccc004c3d900130004004c01b00132a94004cb4300132c4c004cae30013286c004c1110013002c004c0210013167c004c0e1001323ac004c035070100060028001801a00066bf80018c5200060c480018d0e0006667800193aa0006060800185fe00060cf80019b4e00061da800180560006003800187b20006722800182e600065998001872a00066d8800180ee0006040800182de0006228800185ae00061d1800187de000677e80019442000601480018012000635080018002009e1748027a03e009e01c8027954a009e01e8027806e009e0138041868a01062478041803201060828041850a010602180418ed201064858041968601067c580418cb2010610f804187ce0106768804192ea010670f806480732a941f44035852601d200dc037012d001600d8005806a00160478005966600160128005891e001614680058afa001611b8005897200163fa8005848e001616e80059216001659f8005801a001607d8005800a00e65978039806e00e602280398072010623c80418622010604180418a36010629080418a2201060658041904a010615c8041906201063b080419362225a01cc3f1007300d401cc08f0073123c01cc7f5007300f401cc2650073056401cc0ff0073089c01cc229009500d60348035851a00d621c8035806a00e659f8039804200e60058039803600e62cf803985ba00e6019803987e200e600d803981fe0c8201ac28d006b2ccc01ac025006b0b7401ac01b006b01e401ac089006b00d401cc5d30073016c01cc039008320ac020c7b500830d942f9403585ba00d601a82ea80772ccc01dc5d7030d00e65998039891a00e602d80398076019a01ac041006b01e401ac09d006b0b7401ac28d006b2ccc01ac025006b022401ac005006b056401ac0eb006b038c01ac0e9006b195401ac039006b2d0401ac035009f013c029c6bb00b5013e00d804f9666013e32a804f8016013e010804f967e013e2cf804f9682013e273804f85ba013e002804f965e013e263804f829a032a020c28d0871006e16e801b9686006e03f801b800a006e597801b9666006e012801b80a6006e0b2801b8b82006e23c801b81ae006e067801b802a006e2a4801b816e2d02002c02d000b0b74002c04f000b006c002c159000b0c44002c7b5000b2ccc002c00500831754020c04100bb2d0c02ec07f00bb1fd402ec48f00bb01e402ec8270bc10106006804185ba01060278041803601060ac8041966601062ea8041862201063da8041800a010602e8041851a010602080a1805a02862cc80a18bb202862f080a1904e028603c80a1891e028614380a188f6028608b80a18fea028649d80a1967e028613280a18c2e028608d80a191f604e200dc0591665001e003801a800b0ffc002409d873e0012001c00303e9006600c800480e701cc0024027804e001204cc0ab000901be0378004812f0394002409382820012048c027000901160228004811f2944002408b80062632044c003011305a40024009801206fa043c00702f1020e11580048103001c366407f8d52001203dc4210009011e023800480f3000c17a4077800e0c3a03ac8c5000901b600181a280d7001c0e3406980062632033c00307d9019600383a080c3000c31d405d832a001202cc4690009015e00383ba80a7000c3f0404f80061bb2026c5bd0009012e2a780048093130c00240438f760012020c725000900f652d8004806f296400240338b52) (q (ReplayFast.packedGroup 5 0x34000c00f0003022c000c07900030634000c5f300030004004c0130013073c004c4b900131484004cb130013167c004c00900230444008c06d00232174008c2830023086c008c82300230d9c122400f800a003e003800f862e003e1c6800f9686003e1ec800f82b2003e005800f8062003e019800f8b3e03fa000cb3300030004007c007001f0014007c003001f0c5c007c38d001f2d0c007c385001f0f64007c159001f0164007cb2f001f002c007c025001f09a4007c08b001f01e4007c18d001f1404007c5f3001f004c007c09f001f0214007c1cf001f00fc007c59f001f169c007c14d001f03fc007c2c50bb9001e5998007800a001e59f800780d2001e11e800796a2001e003800f9682003e1b0800f965e003e1e48058800f000c003cb33000f0014003c269000f287c24f4003807a000e001800780222d0a001c0050007000c003c1590735000e5998003800e000e00780039596000e80f80039586000e01b80039592000e0478003891e000e02c80038036000e59f80039da2000e4ba80038022000e550800380e6000e7c58003825a000e4e2800384ee000e070800395d6000e578800392ca000e6d880038006005603180159fae00561748015801a005670f8015868a00566bf8015810e00563d880159fc200561b980158f5e0daa007c011001f002c007401182ca0062007cb33001f00dc007c045001f2c4c007cadb001f0244007c04d001f006c007cb3f001f04b4007c5ef001f25cc007c0e1001f25f4007c4cf001f0124007c023001f17cc007c78d001f06d402840078002391a002cb3700032a94000c01100030004002c1051665000600280018002001e59f80078022001e007800781262d02002c001000b2cfc002c01b000b0044002c005000f024c003cb41000f2ccc003c7af000f0004003cb3f000f0054003c23d000f001c00ec021003b038400ecb1b003b2d4400ec439003b0d8400ec55b003b2cbc00ecb0b003b17540d04015802200560038015811e0056005801593e60056010802e8023001c008c011002b005400ec001003b2cfc00ec01b003b2ccc00ec025003b08f400ecb51003b007400fc7b5003f007c013c361004f2cbc013c02d004f1754013c21d00c1007e599801f804a007e2a48b40803b001400ec001003b2cfc00ec01b003b10e400ec55b003b008400ec36312ad00460008011967e0046008801b891e006e047890a80232ccc008c02500230004008cb3f0023007c008cb4300230e4c008c165002301fc008c0390023113c008c099002301a4008c0790023061c008c90b00232d44008c5ab0411001e01e80079666001e01c800780be) (ReplayFast.packedGroup 2 0x600065998001800a000600080079682001e1348007943e127a000c00300032ccc000c0710003005c000c00500032ccc000c0030003001c000c3e300030c5c000c38d00032d0c000c20100030e14000c3d900030564000c05900032cbc000c7b500030584000c00b00030094000c2690003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa000000010000000120002000000000100020000000000001180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa000000010000000120002000000000100020000000000001180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa000000010000000120002000000000100020000000000001180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 60, 113, 128, 169, 185, 188, 220, 253, 255] 0xa000000010000000120002000000000100020000000000001180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
