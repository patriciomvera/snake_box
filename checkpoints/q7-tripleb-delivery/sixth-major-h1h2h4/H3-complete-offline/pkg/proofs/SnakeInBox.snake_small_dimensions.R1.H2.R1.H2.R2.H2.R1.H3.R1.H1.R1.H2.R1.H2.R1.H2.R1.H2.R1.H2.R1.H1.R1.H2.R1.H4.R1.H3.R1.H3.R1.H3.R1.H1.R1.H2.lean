import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0xa213c26811) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1aa1742a845) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca19431825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3345686d)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd9dac248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0x101153) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x10218428821) (leaf 0x131832))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f2fc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c23827) (leaf 0x110619268))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdf5b736c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb224a)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xea1742a853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1a214427849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba36c668cb)) (leaf 0x34c3985b0a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2781f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d436865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdbdb024a)) (leaf 0x3703005c8b61682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c631461883)) (.fork (leaf 0xb215429845) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f80e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2444688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xb615429843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x10c15f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108a0f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12681c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346584d)) (.fork (leaf 0xc21742a81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102145) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c32849) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc214427849) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1aa1d42a845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107131) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1a432825) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12589a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x108153) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4581300)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1962ac45883) (leaf 0x143856))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb836e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc214426849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1101c7)) (.fork (leaf 0xc21642a849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba15426845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x124818)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1a21842884f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba36c6a8d3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ca1b432825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1aa1642a853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1021842f821) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x10f195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xa213c2684b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c861) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd8daa248)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2744680d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1a21442784d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10f1e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1aa1d42e855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbc5712e0)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69853)) (.fork (leaf 0xda1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12581a)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103153) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16626c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642a819) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc3d802fe)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdfdb824c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1a214427811) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1be17c2781f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x10d1c7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea15429845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11b806)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394568a5)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e1bd)) (.fork (leaf 0xc214427811) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11218f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c6a8d3)) (leaf 0x34c398570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x130830))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca35462845)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda19422825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdbdb035e)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xea1642a853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb5563234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f88e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c62ac51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xb615429813) (leaf 0x129822))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xf61b435863) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xf21642a849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12689c)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1642a845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd85a9248)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105145) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xd219c32829) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe214427849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x121812)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa33462845)) (.fork (leaf 0x1aa15422815) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0xba1642a853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4561234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4d82302)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xee19c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe05b924c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe214426849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xc21642a819) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x124898)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346588d)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe214427811) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1be17c2d84f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae31c61847)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca19422825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xba15429845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1cc32855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1021842c851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c434851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1a433847) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1aa1d42c855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xca18c22825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x141852))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd95ab248)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292426984db015613e413743e3947e06742a682e487c3067427443d393f627721e8ca4103220ada1e7c24706010f3610a8a3e878b286c4f989bf14590f0651c80a30616042a1dfc96712d6295a1dcc905077108de11b88dd0773242413843b78d5228e21d4c0af05590e7e0a2814704dd0e76557879a8737290415b8a9d05650e660578a40846f291c46c823711b90e5e2468493072b228c49c439387f61004137439184f6111c21a8090871f3b8477842ed85da35021c6c2ed1a7d0e2e1768d3c870f0bb469d437f85da34e214fc29f18a50df614f8c5086eb0a7c6274373853e31321b7c29f18950a961528c4486bb0a946214357854a31021aac2a5187d0d4e1528c3c85530aa46134351855230921a7c2a918450d361548c2086970aa460f43498016305a1a2c2df177d0d0e16f8bbc86830b7c5dd433985be2ee219bc2ab17390b261648b8c86630b245c542cd859a2dfa170c2cd16f90a9e5b782e1054e2d82192c2e116b90c8e51b8708864328d41c3431194620dd2183ca3106e50146518805085f30dbc4258a4885ef1a0c51087e885e71d5437d873c85e309ec31788ab0c490bb669a80011a6d0b961088a3e805704e4015813e813309ec45488c3148e026404841f383e61cfa169ca4307aa01ac1ee42c7947a1cf456b873a85872e545cb80a78c72029c52342a9983609fc60e42a5987230ec0d0c1a114810a8e6148a951855075e62a8c570397072c0eb8a3d0e4628fa14fcc47051e31220d3cc07180a2f645468bda822b04545f8400b801630045f8829d00160b7416f8c01034e2ebc5df8bd100160b7c1558c01034e300c5f38be917b22f6c5e68bbd05ca2eb214ecbc315162f120d3cbf1174a2a045d3400b85da069c16f8bc105ba2ecc1698ba305922e4c151829f054a0aa4161829d00163bbc7768b228017002c598429d853a2cfa161c2c316910aa61548b56854b0a945b3429f853e2dda151c2c71709069e16f82dd05560b241668bd517ae2f0c5e28bbf175e2ec45d28b9f171a2dfc17882a705462d7c5b08b5b169e069c5a642f196de2da409242ed85be0b741558beb17da2f645ed82e317a22efc5d882e5973a2e5453d8b9685c72f6c5ec8bc3150e2f12170c2e1169609e45a642e185462d3a16fcbb5051a2eda16ec2ab05a62e82155c2dd05be0aac15382a316e22dcc5b58b5f16c22d6c5a781a516990b7e1668b8085bb0b245c742d385a60b341638b8285a70b245c842cd96f2000c5bd42c9970e09ec5c442c7853e0aac5ba429f854a0a7c5b242a585520a945aa42a985860aa45a342c385860b1c7768eeb16410b1e0058b2e85870a7459e42ab853e0a9c5b1429f854a0a7c5a942a585520a945a242a985520aac7758ee9163d0aae0058b2c85530a7459d42a7853e0a8c5a8429f854a0a7c5a142a5854a0a9c7748ee716390a9e0058b2a854b0a7459c42a3853e2d0415182a51dca3b8c58c42a580162c9a151c29d16690a7e14f82a31dce3b9458d42a380162ca214fcb37053b28d4599400b94622c92004c00915aa002a14cc00915a6002a14ac00915a2002a149c009159e002a148c009158e002a003c0091566002a002c00514ce001a147c00514ca001a146c00514c6001a001c00514c2001a000c00114be000a13fc00114ba000a13dc00114b6000a13cc00114b2000a138ca371466294a137ca3514622942135ca33146e293a134ca31146a2932133c9d1001509864e7800a84bf25e4005425792ee002a128c869000d0916433800684872194003423990c6001a11bc861000d08c642f8006842720bc001420f9056000a106c8270005082e41280028413208400542078e36001a102c717000d0806375800283eb1ba400141ef8dca000a0f5c6e30005078e32f800683bf196c00341d38c46000a0dcc621000506de30d8006836b186400341b38c2e001a0d8c615000d06be3088006835b178c00141ab8bc2000a0d4c5dd0005069e2ed8002834b176400141a3800e175c002419f800e1754002418d800e1744002418b800e173c0024189800e173400241878006172c000416d80061724000416b8006171c00041698006171400041678006170c00041618006170400041558b7200220a9c5b7001104de2da8008826b164c004412d8b220022095c55f001104862ad8008823f1284004411b893a0022081c39d000903f61cd800481f70e6400240f7872e0012079c395000903be1c9800481c70e4400240cb871e0012064c38d0009031e1c58004818b0d5c00040c386a20002060c34f000102fe1a68000817b0d2c00040bb8692000205cc345001102de0dc8004816b06dc00240b3836a0012055c1b3000902560d88004811f06bc002408d835a0012045c1ab000902260d48004810f069c002408581960012040c0c7000901fe062800480fb030c002407b8182001203cc0bf000901de05e800480eb02ec002407381720012038c081000901be03f800480db01f4002406b80f6001202ac079000900c603b8004805f01d4002402d80e60012015c071000900a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x25344a38a43074a0f521f9c55514890d2652183dd14d60f621a1ca41056a0ab427880770a3d086610c8a3e866f29141d1848d0b210cce51c810f14d6042a171c9e1114a291a16fca4105720ad216ec5f1110d0aae1998a408553060c25e42a5947a060c18b81f8835f290c0d781b511090a8e22e890b148d0a7e1f98a44830b09e42f341838306061451e41159156229c13541139b52104c6d540f1926e2c34499400b854616e414f82a5059230dc1548343066e002c15582dd05be305c6028c1917860b8c0898bc51786301c6028b95172e03c43478a3882272e745d88115178630145d28112822b2efc5d68bbd17a62f9c08a8bfc866f0cdc5e68349034e2f8a1a1c349034e0d0c5f38bff001630622dcc1d718c10a8e63a8c730b72318c1518c648b730b24619835d06fa0d460eb8c5e85930d442dc834117fe0b241a18be88b7330541a08bf917e2304c6038a8f18090d061648be517c60b8c166c2a717910b261538337179d0a9e1a085b90b760b2416685b7054d16ee1618b9a8b7308545d545b796d201a45b545b59a4e001c69445b39ac600146b245b19ae20ed46b945739c5625bc714453d8a7a15cc5248e8b13763a2229eca430a7a15cc5248e89137a3a2a29eca3d1d1214f474545739d1214cc7454205840a3acc2b68eb0840b29241028eb30ae63ac2102c20514950d1676882991da5002676c80091db50d0e19b8bd3068a085416e8bae866f0d0c2d882c3066d16c610a8bac85872e541618a39014a2e5a2d6ca451aae0e146aa42ad855a290210acba501622e9a108cc05180e1b6c36c8270811328fc10880890429169e2f9873e8b3339b42818e6e8b2f090452a45959482065427042b7856e29022b9c5730b2715b45244591948a0e4c137857980ba0fd22bbc739147915be03183ec8adb27e42bb8a4a8ad7092412582688ad327d452445658a5614d452a455f8d4e28e22aeca7d0511156e51e817b043e07fa2acc2bb02f60a2a2a8c39f04de0114088454f8afa0afc1434547849602422a2c2bb049205c41454521949214c425784d28a3f13e427d826e8a33036406e82688a2f29141f983f714e5145644b88a104e1144e5238845128e22a4288c9f509f90ed61da8a448a1f0e4c1eb44fd91b2291a273c9991491138615d82b489bb0ab4159808b09a30af413744c18146041a25fc93b15de24f225ec28514ee0a22259c17d086112b61da852689531d2c51f406980d22912212c62d0d4501ae460842480530f8c520402380461694525402790da09aa011c023004e01ac01483f4893322fc24c420d9486083424cc86d1269108e33888c1126908167588eb3084627f452340398a96149a01ac919122609c2013c0270072290c01a8975147225441024027804e00c40118025093229021f8c3f11489129e6488ca68943336c1608cdc842723fc57288f883d7238452341b9837207ac135420d948608341098886893f28f43aa871d0de21cea10dca3f04362a6c1e6449d866a050a24dce9d05263a7a24cc32f0285125e3f9832d08c9125619d8142890f09c441f88e0890b29fc09e445f93be2c0c4f244439b9a378221cce35052238da11ccebd0471106619a813c86e329142a983f084db1064763423988323b12102c5a90b5619ac459893883df290c11c8245110905561b88849149104c651e8739040a1cda01dc6650c4900de522855307e5009e01385a51495009e02a8037004e00d40128a39004600ec098826d007201ac0148155148a123424884890926290c4a888b3091e28f42428279144616742d2893d127221b4338869304d61c7452084390de607bc37b81eb0dea277452482470b0a0c041428303057e125221cc4430e6d055602a8037004e00d40128a39004600ec098826d147a00e4521806b005209e40aa8a45091a122424985a5090a254420a8a23116624e449e859d0ce221b41358a410e3a119422f86f303de1bdc0f586f513ba2924123858508720a0c1428303090d125621c8a54891f19dc5108938890f0afc52a4485947e154c1e644718eae1d6c52b4439852610e2237ce6d09fa39ba21cc52909ea150c2b044239d62160c75944199d820a54761427d8f161e2413542758ce21a8a10dc21b147d09b6520843904fa09b405880351472029c01b8a3d0072290c018806b0076000c01380290046009413c8a7f0b5216942d085ab0b3a292c4a888b308ca1a8c3358671027a25bc49e886d04d6291438e848908be291452580a703d61bd437881ef1492276c4ee82471426161418082750606152c25282b507e6149c27083850a5213542178a550832108a232c807079d117e51e87370887152c208443d947a1cdc57b8734887300d401d8039148600dc51e8a39014e105221aca07141a295a218c4d715721362217c8fd162623da214c19d0a9a087213eca3f066a28fc02a8027004609f41e6441594721fcc20a4411937227042088a48884f21144fa899884fb154c5224237846e291a136c26d026201ac014802307e909b601b8a3d006a09b413e8a39014e00e4521803b004e009418087f30829109645f826a87eb29141fa8abb07e10fd61fa8a448847291c452895b0772211c46f4185830a1c0452440b18162290220ec3350601106614a84610b31105e41c8886882b28e44a886770d4510462528526874f0e9c1d0826887d7)) (q (ReplayFast.packedGroup 6 0x324a1a9c1d706a631fa0ebc34b03ae31aa019c00f001a09e403183a70065126e3af823b0b7900ee45d862b04f61dfc325803a871f27244e3437b93921c3a1bcc58f06f50d762d78378854f0a9c1ae42c3854e2fd4161853d18190d2e153834b071e2fda102c49b0409197624d865c8cb3196432e46a79cd639ea352ce691cf51a8e7358e788d4339a473c469f9c96397234dce4b1cb51a6670c838a8d2f37dc70546959bea382a349cdf71c111a466fa8e088d1f37346f146879b4a36ea342cda71b7519f66d38dbc8cdb0dcc6c842ed9a020bb2333cd0305d9199666b8cec8cc733646774661995e3302005c00b193d0df60058c9c86bb2fd41a542a786ba0a9c5e5435d978e2f82004cec900110d467648ecc81af035c64342e181ae3212005c0d700163222164c2e118d9035e330835106fa0d7406b82c9186919861708c708cbf0b8463740099d960022136cebf04d9081675782048cbb3ab410245d39d56174a32dcea90ba5126e743849a8cb33a1424d45b79d0616da2b9ce810b6d0e3673f838c8717389c1c543879c4a0e1a21cce23087215cc7174439887238ea32bcde70cab374c329cdc30ca336b42dacd970b6716b46c143739aa20dca1abcd4f06ad0d566a683548b6335241a645ad855616c42d98d470b5a35622d9c5b31acd16c62d88d7485db345417643399a220ce2198cd0f06610dfe68583248557193c1bf85b51a120aac68e45b58b6a34aa327ccf30c9b337c324ccc90c8f32cc321cca50c83323c1b7cc7b06a7075c633434b98160b0a0ebc53d03ae0dbc1a98c2d18120d2a0ebc1d718b114f65f9838f978e2f7210acb5b04290d165ac821480130e3c00483451dad00260048ede871f0e3c29e83451da914f60048edc8937126c74d853d1d21126e24d8ea48b6f16dc74c853d1d1d16de24d8ea2871b0e3474b853d1d190e3624d8ea087170e2c2b98e32871710e471f4387870e15cc7184387887238f21bac3750ae638b21bac4391c710dce1b983750b5a35821bac5b31add0dce2d88d7c86af0d5c1b985ad1abd0dce2d98d6c86af16c46bd435586aa0d5c2d68d5c86af16cc6b543558b6235e21a6c34d06aa16b46ad43558b6635a21a6c5b11aed0bb6176834d055634921a6c5b51a650ce61c683390556348a19cc5b51a610cc61c5833105563482198c5b51a5d0c961c383250556347a192c5b51a590b86170837501ae30c41ab42e183ae3172161c2c306e60d541a68c2e8587075c62d421586720854161833105c20c942db45fb8bf6012c51c463d9d260fcc74a46299c3e38743148e1d08fe387a314c94d148d124e2498a4485c715c42c2858105c5137626e8a408a8f09ec057854682df09fc0e8819702dd189613d86290c49169e13f84ab02ee05ba2aeca3d0eb2169a048c27b019e02bc04844e1857605ec2ae85588967292427d84b2832329040c884e0839f09fc0e7819902dd109651c866f084918ee50983e1148111963f9846485e70bcc51e4639874a2912318c30b079d121652589f712f62772178c6890ef20bc2016c06d005a050a1dbca390d4a2b841db41fd926a2bb449e41fb947a07ec54881fc828312140a0443188622922066c28d0199001e00388228c4f1cfc51e444b8896291a311c001106518864cd8a48852b0a5450c410b821628e230fc6a3147118763508a388c371a9451c461991be291a30bc8db148d0d6600083588c2b223c5214613911a290a269c4d31491184613f816e88931124523444d889a291a227c44f148d114e2298a4689470a44251445188a2291a307c27b012104160828a38821f043c51c4107820e28e2084c109147104360868a3887ab0f54521456184f200ca10bc217147d136e26d8a4889af135c52444d589aa292226cc4d9149106ee14781ba85270a4c2b040838006020a0fbc1f714790c8e0fe8a3c83ff07fc51e41a183420c8a158c2b114810ace1598a40855f0abc5204347800e0d1a15ac2b514810fbe1f78a4487bb0f7452143db87b6290a1ebc3d7148518364ce8a488c171cec51e46098e6a28f2303c73d1479180e4428a428bff1cdc51e45ef934229222f3c8871485179614c8a2c87ef0fdc52243ed87da29122f1c9e3149517464ed8a4a8a0b265c52444ff93ca292a1a7c9e114950d064ee8a4a859b09ec312429d89fe141452a404d949226e42b684e6809701340258a430bfe28f206bc34f01ae303c6038c05053a035c60781a7180a301c60886cb17e22fd45ef82cd178603b45e2429d9472053206bc5d106822fc414e85e30ba2035c1668be1178e0ce410a82c306620b842db832516b229b45ad45e38ba228e45ed8bdf01ae0b3214ecbd917be0a7416640d79786035c5e245e19bf200d46fd41f983f228f22efc3af076609a2075c0eb01ce09a22eeca3f03a2065c17245db92662c2449c45d999161d746464427884e29222ebc4b104d110a6038802f0851175656285268b6f16dc5b6434186822fe2102c2051d6d174e1028eb48ba30d045fd42c385862e6210ac2151751173e4448a428b9b0a1c54b828a8b97211447045c982fe02dc14445c79b52100c6d545c59bf2242c6fd45c392a2126449a886f04d5170652183d501de0f5a2dfc3b5076224d22dec763047e09c4002826e8557346c1558d188b7733ac6678cc687b30f6452145b99472041c54181048aab) (q (ReplayFast.packedGroup 6 0x14bc52486ff137a17fa3d2c8150d8d1cb62d585a506811b7e040807b05010e161c28a448d330d2c399404d949220ec026463d948e1cb430b447f88fe1a621bac6df08fe0dd21c6c63d071910e623f84388cbf0d1432f437f8c520dfa155c3450c5208541558d9e86ab18a41aa458f868a08542c78cfa86af18a41ab466d8c5219b2170c34505c10b261a282c883af08541a281d681af0d1406b434d842a18a41a2834d1bd1193610a83450c5219321d3c345042a0e9a29ec345042a14f2192c215068a18a41928dc48b6b08541a285b48b5f0d1410a85ae8f4708541a2858f19e90dbe1a2821506dd0d4e1a2821506a50d2e1a282150695069e1a28215034d198600586608cb318f432c42058c7a081232ec63d0cb916de31e85b68ae718f42b9469f8dbe1a7a34dc6df0d350e1e23f8386871711fc70d838a8f431b7c72346738dbe3922337c66f0ce609aa17cc9630bc9055617c8155148d1e7e0cd86108f3b0cbc318479b949209bc28f836909a91e5e0fc805503fd1e560ce82b48f1b2a9429345f3894233a22aeca3d0aba17cc3ac878c8f271da42518a548f230434534810a81e703cc137478f947a189c3c6caf30aed07de51e8049062e07da3c3ca43080201141ed4785948e028c2c084488d97301c3658c048f07060c37f828a8f03057c0ae85648eef16a42d589388eeb39dc72f8e628ee728f42f68771900217fa3b7c215068a0d4c253836f0bb231e23b5c3d70ed30ff41ff8a548ecf291415e82bb0b220e4c1c083f689fb028c05284fc8ea721bc3a8c94712691d3e51c810914ee04323a6c5370382149a3a5c09d057a0a2a19eca39009211f419e46f18b021bc23a4cd95148a36dc6dc87438b8e3674385cd7f1b111ba66d98db50b8e35fc32546e784da196c11c874686fb1fcc0518a3880170d141be86e718ee1b943a1800a8dcf0b8400546e5844e318a36fce410976390a1a2cc29030630aa10ac6df042a17ec1a246df947a1b7c10a870b147217f41a246df94860d1402782148c531b9452386df0dd2290a23fce1f1c3a11fc31486e7148511fe23f8a388e8f3b3c00447438592035a340c6810c0a1af239fc51507e9037651c80dd061e00f4083473d8bb2319239dc54b09d11ce651e803d0a6206040fc405980b2008c2b04737935a26ac138473588f2120452a4733980e0534602473180c61cbe01e85608e5b2b840f5472b937614ca394ca3d13721bfc21e45338a6629222e7c36306b108c62e782310bcd0d661c1835888ff1ca44b2847f14851ca64b08a468e47040c231826e8e3702d413746138c26185238cc40904dd1c5e51e87550df60bcc56d86268e2b14a452a47138eaa09c2388c0b105591c3e2378e748de3028c37842c3991608d464642a78bb231e42d941a7854e069c161470d809617e40834347845e058c1a3470b868a012c10a47099b661c1e6c48d9c8e0b322c3b48c8c8e0739b44d68e6e8063042c0188106844f322c1138c8c89db13b455d84f08e0328f437d87690c0d1be67298e6286ef291c17c8a3106ed1bde645876319191bc60c0828284bb060426c41e383d6078c27e425b84b6097413446ef849a093c13446ed815a0332375cc8b0ebe3232374cd4302aa3512373ce1d0906387a372cd4305f2351236bc4f70dad184e56d86128dc70cd409c460f9be23812049c0930c1d1b867028e148dbf350c1b68d448dbb395c7328e7485470a8c13746d789ea295208dc11b02151b5638e872104d51b4e65c8cce8beb26e451e455f8be209aa0daca39148617d42e780df036a2b7c2af45eb8c560b320c2c5eb030918d642281b18bce06c430a4487948e08dc1dc8635090d1b4652185f91372179a367ca3912b617e4362ca390c6e200430f45938fe61b122c2c5850b25037e0da81b10c35036e06d80df04d10db617c836d148d1b36521853700920f52364c2b115320aca361c26b0d860612363c7ed0d8b1c7c3f446c38e561ca413546c1838a09a235fc7270e4a09aa35ec5f103091aee1eb8ab707b50f16523862f140a291c42283c48d7320ec311463f84d215ac0b745d78c7e18922b6c4bb094a12d452489f70681158e2b1856c814f029c51c41fb947a088c02381fa8aeb15d42b6c56d0681130625785d6867b28e418b84c084cb0c9c19e8a5484c70994131826883ef28f429d818103ee2a7c0fc46b7843e088c13745839102220c273456d8ada160c52446b5947a0c5c0ba81f88d6700fc0ec85608907120c4ae8a468d6325ec4be826a8d5f1abc4a6847f148d1abe4a98a428d5b25344a3894b148628e429b804907ad0be617c884714850f16523894709f90a664a7829910060f12355ca39021e29e408446a98a5e0e9429346579ca239821bace451c420dd232acdfd1c1d194e6ea8dee8ca337546f4464f9b5e3712326c2ab1b31192e6c28d988b6336146cf437f86fe16c2324cce119e9191e6708cfa874f0e9c6654643996a332a320ccb519a10dbe1b78ca683af075c64145bd98d2320a2dac1d718f916ce6348c7c8b5b16b432b8dfe8b5b0d3432a8dea869b0d343298dd6869b0c943288dc6864b0c942da8db0864b0aac2d98d9a855716b4192834d0556352a2d6c5ad1b0d0c962d783250c9e34322d7c58f0c9a33da2c7c53d0c92338a29ec3a70c8e33321d3c3a70c8632da1d3c36f0c8232a21b7c35306de) (ReplayFast.packedGroup 6 0x129448dc5310a4d245e51c895b0bf2187a3a4cda30e910f4e52588a907a51b8e03386e2921f060418486ef01360a0a486ca4b144222cc2e84907949205fc27d84d89207160414149018b0a27dc14148ff8a16143413748fb8d5e11dc23e89351152291a3b6cc8b0eda3232479c4a119c91f6628687d88a7314e43958a4291db36a46d581130e31239e40787890ff5189e3138adb0c0d1fd63f587f514ad20264048a4691cb06a43c743bf8eae1d6c1df48e1800a09c246fca210ef61e923ecc50b0fb11d4e34587528bd328f43ac85e90f1d2376520832f0566022c15648db811a13ca46cc289050a0c6c052861e91af02ac26d4809901208da376c09d0dd9222652389051111212e056884a91ab06743ff482f944220ba469c2bf05722952468c0ad10a5233e52082bb032a0862466ca4507ee29cc14f48cb8efa1dfc13548c99b5214546d548c7948a155c03383ec918b28e40a2885087c3155c1f048c3949622f42e848b1947e0cb40ea83e28d3f341c18d8d0481af1a7c06b88af1901035e06b8c98915f322c6468c79155231da0fac1b304e1074e0e981f504d5229e12484b90f3d228605183170506227e55582808fb711d43ed43e18b120f820c2c86f03091cc60e68730913b28e423e80490b7119fe33d867f04d508965228067091a0fb2110c2250442295244dc8f5161623da44bc26f09a20284066c07b00fe01cc066489598ca16f451e8c95192e089c63b85b2907320e408a8622912719a43f4488f8b8a3802446ca3d0eaa1bf4303488b870a0fb2444c8430c79221e521883b0da122161448a7d0515220e459896d12651dae66d82d719b9198e3318cd3198d1a6e47288e71265186e4a388a9127d077e30d81df0c3d073e0bc81ce8ce7290c2b2876a88ff11fc339438b871619ca1aac38b0d350cc6198835485c30b8464c469f81ae326a339c6730d3d0dce3398e5886af0d5c31483731b2522061ab8d8e900f0d5c6c643879c2e0e1a0f9c5fb03e50c7e2c68a4086370c6c51e831f100e28e2407cb03101d08fe2c4823e8f4f14dc3d3487f94961dec2424795948216343ca46818e421a02398c0d10e611ace1d686b290cf0ebc43341bf80c206fa158c8bf056120967368e6f0b32209235dc6bb14850c1e0aa83068b7b197c2de487d929619ac49c487b8b560d3a09fc0ad027d217e42f8a4082770cd409d487994421f1243bc9fb069d21d625b8873897209a2438c77b068121ae4fa8a4a90d321145214867896e0d62432ce15070d218e2c684fe90c30c341818a5490bf0cbc1cd410d86160a1a082c10d150a041224ec06109390e564a5839490bb0394074826890b72114368485988fe1a6a397c4d1043106fe06881bf0e5d215e1a9836f094e089c63b446388c617145234855929624e2429c13f14e6050a039c07300ee0a1a428ca39013a0cca188c15506211e8670084398f42384421c46c9803e005c52084d1015a1b22427c3a5106a16fa20cc067083102063648a4080ff01fc042828680f701ec04082869097007c00b8a41065e1372389c7590e251bb600f801d002e134437644639bf2118c6fd4775980e30140a847479c9a394c73386a70cb209b43a382390cb61dd42b945e594021792370cdf10dc20e1a206cdab1b52103452246558caa0dd2408c7c5004f21bc013413b80ce04ea36cca3f03aa20420a6c14d0db228e2424c4fb032a13b2423c32f027d1e463c88a3882bf1b5c0af81650a3d01f6141807d051121066678ce48ee328f42fc87708d3328e45ed86988f8715cc36ec6730db919e633c87c2906b251c52148338086088c1014831927a2bac49946ed873e1bb2268c2bb09a1128e3b484a281c713a407184f089cf292437e84e6904f22c445a826a853b077400683ad007e209a0a4c14902960a741cf482f8d0620b238ac52d0e2912664a388a90ea61264135482d916625b42ed482b848e153a414c4931166176a3a8c8a90ea1209e13485190ac120962848a54904728e44a885f90c352086454894b1269207e17f8cf087b3290c1ec8ab507ad2076521852f0a1d206e06780d104d120663578938902719cc72b48118aa60b923f8c7f1136a1792407c499126a21bc13e480b8146144a251c52b0aca1eac23d84890945202631982709007154c35447ff8a9a13a23fec54d09e11fee345868904d51fde09c8a830275114e05888f486db060c282415586da0554521444d948e114c53c844c8fdf0da413747df80ce0dc23edc6af126917be2f78a488ecf124c3b340a780ba0502052c0a5014d1f6639b800304dd1ece3d98a3e8bdf188457985ee8a1f290c1d2850e8f7f05c415d84bc83330664274468d8cee1a3412187be856325ec35c421994820ad453f82b0842f28fc10b8a7104311f5e0ba87c7862e0a0a3e2c6770f87254449a47c1948611f436646b990da1ae23dfca39008a11f408647bd909e13a23d7c47d0f5d1eee18f82828f731fdc3f98105008a28e23dbc68b0d12009a3dac6770d1a090c08747b380b61ec619d82e48c2b291414f83f714e5105651c85f90829090e33b8147147101d609e8075027106c630a81b1048609c211fca4b0b1a22cc1a74109820e01ec084423b9916323411d823f04dd1ebe521836b0a5e0f5204ac283012a0a1a3d6ca4306ca0f723d5c149029629523d4c171031f063c30847a7947a)))) (q (q (ReplayFast.packedGroup 6 0x9b4404457b948a36542e3857a84db20fc31e400984da0022508ccc7066106c60f181b103d527967008386921322046d048e393ca232230cc6330c310716319890911c505d60e28174941f14543014a0b9b2a29146c587471b3a35fc2e389d2941303b446249df9afe25d24eac1a70b6526866d086579b6e265a1c6cde50ca108e672a8e631cee15cc102826d001208e41c68e711ce611bc7268656932735fc3a3490f8c5a204247ec05d010520e66588cb90c82277a11ecc8b047a32323a3c5b11336365432546e7996214f44b1898906fd0b4648488fc859f0b44167876889bb007c05684dc8d4f39b43ec8e6e8ccf37644ea429d86e61d1c732846f1cea1a9c37341cf802a0034487418790da061c41c4011895609340e7400f8022003c14e43578cce0d5a176c2ed06ad19b6333866c86a30bb4336426d84da0d42347c9930d1d26664c98dde932f264c6ee42e185c2266206bc0d713310ce667f8338931b325c4cb44a38a6a128a359c6b3147925fe4d08a46808f011c52148c39186292a46fca450926019c1f848298d06237a327c48d1051158e25d856281a3034432741f3830607ca190c385064123ce4798a4083a702144bf41ad835a074a0e3c1c713191f0e6f887c286571eac1958a54814f051c0534a05815e09a2048c097012128066f889a482af01740ab813c93fb38146f28df092bf0e7c09e47a3815e04e22a3c09b0a8d17964af85e486ff1e8c1bf49d59c0a37b44ea49a590b238144d249f999ca191a479ccc711e5163e6f28dec8663163c19849f38ce219d41354619921218624f8c4a70c8126fe17a82fb05590c8e0ff8a690645225644a8996933736d44cd47098e1226fa4f5cc0702ae30124f3ca4909b62a4c26a498d81d226324f2c28f11d91926324837e8c9b084432649e3867604e24f0c3731cc919262e986488af736744e943cf865e0f3a27bca490af613dc26a49df94821284672403d807a09a229dca3d009214ea0b1c16302bd27763d5874e85bf290419382de93b733f419c49d99cda23fc73745a7992a265a0e1c1c30b4d1eb61fd87ac93ab2194700881308721d1a4e9cdb3133509662d984a684ab095412c826888d7124c23584be93a3251c0fe49cf9bb237b23cec0d30f39273655582ae93970a1454882869393129c65d45d3894e190a11cc5d30471271e6c58d9c938b37b44e0cdb3137f266c6ec44099b5210246d546e98dd2266a3afcc8b191a08ec146875e9377398c6ec8e53135f37b43d049ad99f20cc24d4c4a71976333a4d2c8650d42204c7328e750dcf15cc37349a38e12266a2d7c5af06fd268642289f503c5267e73687371cdd1ace3aa86fd0c1519ee12881ea80c3018406886b28baf19ec2eb432b865604f24cec7ab10a5193e01f80328c0302542a841858c020612326c64d064a193c4bbc5c71afd25d6325864e90e3292c4fd887092e70e7c0a04971815a09ba4a1c971149124ee63b893b147d1c266ca8a45148636042e38708927716d444445b78b6e1b9a444c4a70e7a0d12374cd95148a362c6ce86e890fb0ae415b4857911220223afc75f0ec609c20bac175114d1a7e2c6858909fd0b5e66d82d719b9196e146827080af06540dd40238046015a314c65b047116b6335896d12750dd6451896d10f90d164b9894310ad08564ba894312e61a7c1ba8629042a0d142d68e0e8e8f25dc3a3476f92e6250c3b7464f92ea193a155c97312861a7c155458f928625cc2c7468f92ea1a3a221c9750885075e4a181d6869b25d44a189730d3e0d32326c94312e619321d3c94312e60e9a29ec94312e614f22dac9430b6916be4a189730b5d1e8e4a189730f450dbe4a1897306dd0d4e4a18352834f250c0d344a792e6129a330c9730cc1002e4b9800b195e330a136c97704d908e64bb8238933725d46e4499992e632b24cbc9731955264e4ba8dca80af015c2b0498d808200ca0bbc1770c210c964b989751286365419246e792ee197437349898942331239bc8ff051a1cda4c3c9f50146291a323c6470661261607b84489307292c4fb88708a7714ec0fc498182f2240a461c34f162e230a4bfc103016e09ba49fc845127d25e60c0890292ef3ae418f8eba92eb36fc45b8dc08fbf33542dd42db8fbe291216bc2db05ae09ba4b9cca104a6328a2f9ca41198e334c2f9497189b62a5c26b496f89a21732241c4831485011e023840107b125a6023850e8f8738143e14965902639924aec47d12b91b060e686c092c719241bf481d948609bc022881c809f17ec0278a3c92c30dac1ee495d808a0f7a4aaccb1094232e4420495383021d2e18b874a91f3250c5f8873306a523de47c8b1111ed188e13588270c4525265228553074a0fb24a2c17902dd1a6626882b68697250c1a5869892872f0c5e280ec91e732ec66788f29283201c6d047c390ca1f0a12eca490a620972168c39305a21da2365c17f05090d2e1a581a70d962fc249fca47128e07aa340c86f0d0124c652485810a62060448784c109b124be524826f06d20faa495ca39028e2482494c33119ca33e21e7c309079d249e49385d089fb28e43a7810f0d5e13f22d3c19b0b4d0cc634f833086ff1a7c1bf43398d3e0ce2333c69f0ccd0bb634f82ec8c9b1a7c32643258d3e0c92493cafd09fd248e3358951127d248651c80430d55247e25a8526923b) (q (ReplayFast.packedGroup 6 0x2441c8841f08420c1a06fca4b144221c43bd87ed10fe1bfc4be874d0ff607543f4852707c614e451d4081949629244fa833b00ce28840ce88a501da1a2c34488d10d6217bc1a084ff0d3e09f43ca84ed01021ef43b387d901620b42009c00700262adc2a984a50f19004e2d28a4b114a16a4341896d149227d451089390d5e00dc520819d000e05542a98013097617bc1a0869f04a60cb415a851b0269004e2d28a4b149227d45108a410aa606c4009877b1052075411f832d048e1e8a009c5530f1a00dc6c085a90b4a292c5108375000e154c452868312da171c52080df012e004c70689390d5e06dc1e4830b0a32041a06fc5530b4a290400385c7006e36042d48e0d149628841ba868312da229449c86af036e1d340ec85270b4214e42d28a4b149227d451088a50d0625b4078819d03de13b406f8065001d037e1e485390b4a292c52489f514422294341896d12721abc1ba819d02aa154c06d863f05be0db406f850902ca0bfc3a741658f02059447f41ef9492292c510869f047e25ec13e8279035218fc0c187cf0bfd06de5ed834b0cbe035c0058cb1197a198c5258a21033a17146f28ea701760d7c3ff8dcf0b0e162c73e874d18c6331c1538d950be6255433683390d0e201c2218da11b6e199c2bd8d89135a1e3409b83c90a56207c3d5874e835f03044394135857a0aec287804509961342090c32710f9037e29a852b0aca037c46981350552141201bc0071482169452588a50aa60f2c1de80370b4a292c2d4882e806f019c0308121065628844a388df0c9e289c01b84bf01da1a2c34480bb004e09fc3c48269015e12541cf81af097612942b48340835f292c51085530a4e294c5248a29047e161448341218676019c0ce855301aa12343fb897307f202bc05d81d904d2087425c80b5011e1ff4150816e822f13b416f86d681bf14242818a5481b7292c129856b069e02ec31d40078b4a289452588a5024212ec2928a43148205542a984a5033a1044524842713ea1bf41a084ff0d3e17bc1298a07141a001c09084a5148629042d28a4b01be154c2d28a4b114a29040908525144a12ec2528a4913ea1a7c1a082530972030406d81171496290c5128a490822109c37a88a513ea0d043c58310822f019c19d848d119e257a06fc82f022d001e51c87f312b617e42f281c50c0607bc1388261036e037c0d7889914ae1f4c00382c104310c46341896d0621132e47f80c7818e13aa090ca43024228e44ad87f30bf210945128a410b4a292c45281550aa6019c26184c70b52204433b87890fd2246c0ea88b10c261d142bb44c7948617e44ad88a5149227d44dc81c50c06081c39f44c3892612342474207840e2922188c0270c3504864d280670242289452085a5149622942a981b1033a131c3bd89fb05fe0d3c11f863b145213b405d839f09860c4424a44c78b4a290c19d80670aa6131c2a98585138a1244244824709961e32263c4c7149622944a3819d144a193c235868b10da09f411f84ed09861e32263c7f7149e271405784c70f7521de525877b10ed0c461888526938b154c0d8833b00ce1fdc52782db015e02b40ec842904de28a415083c6934b289452185a5149622942d484408f770764293474984522952368c439138a38021aec35d06ed1ae62508cb10cbe035c65e8cd319d2276c403846f1cbe198433283511cfa07c463182a712aa26b434bcd890e92368c4cb867d1be21a3c34b89a48bf7227c3dd4311815e07620f8c1c1123904865128a431482169452588a502aa154c52489b9128e0b74033833b02421e2429f412182aa290c52489b9128e0b740ce85530362292c4fa88a5069e08fc529863b09da149c10e80bb026e04840f883108a7f1e2c13e8a2d0d6228cc35c43118a7e0c42103c6fd0a0a081c3a041b181ee031c52841178b4a292c51088a50976030419d80671486251c0aa8553149227d44dc834109ce1a7c0ce84b904a61e243c58191055a206c368802712e6045c2f381b10bf61d3a16eca4310de0b72529ca4b114a27d41a0834f0d6218ec13d80bb03b129460ce84ee81ff03fc04a4a4f81760fb2526c33b07c528ee3a286069237070448d444192da1a0c2ed41d983b21102309c5390a4d085e04680b5042d0b663098a4285ab0b6416a826e86570ef416d412b8256141c19540819482020424a814709a128de15386e50b4d28ae19d88d1145528d673e857293bb064c3fe438994720f2429589dc86bb0d741c446d19486009c36840ef818e03bc14f40cd813a0332519c38507d928c618d87f3020d10861ae8420908332e442089ac854f16f42d382a7131928b64a3802708d5257e516895e92e728b44b94a2f870a23d2516c0c701de0fe2468c14511a128ae033839f04de0e4c09e804511be0e5c1ca86af0e9d28a60c984fb09d90f1e15d83c6944f031c07788cc8f4729040ce82b507c6017c26840eb83b2074413480eb0f4511060e88268878f05fc25e428b862a0a2a0d8c15508820f1c0d84541845208bc137453f8a7e0de42a044cb8a5a14a426588d30979288e0a2813e9437339419c4a019b6e3624347857b0d22266450049a1900e268250ac34b1429286603f826e91f328e45ed88f8942f36dc3474a158b7a169a509c5a51152292a434c8690bcd2026476828d1191199e72689971be21a5442c866684db) (ReplayFast.packedGroup 6 0x61e3458689149622a44fa86b102a6132c13e8385030d054e52589f502a5059651285a9083e0dd40038a390d06169452588a912da24e452180810a5e0d2420083fb0aaa00fc52084d102ca12bc260856b012e0c2c2e641658b52289420f8081148614bc2a9878c826314e42978531026215dc0d98271107e0592251c62d122d10960c183bc88270f1c06643ff902a164a1fcc1810f8d0f4e29c852f0a6214a42968a43072228e43f985f90aed0e4605387ab0a3e0e420a9c6b1068104563938725022a054a1e6c13d05e702d41cf42df88261c6215bc13104e1074e46b84d2816b074c16d408d816a023410e420785e61c041e641d787e2074e06483ec82a728e448784148103292451282070b4a292c0408067129622a4261833505b6252420083fb026f292c4fa8a41033a0e0c26880eb12f604dc129827d056e09e405780ad04d2076425d82de826f29041a782470f2903ae1a084ff04a61e52040ca39040e018452485a5149627d451288a51482067419d8081097612e425b869f0ad60e6413440819492169452589f5114a289452084a1033a379451c81370e66081c0308bf117b6171c003855307f203ac0e98a49149627d44528a410036100446f81530802237c00d8a491496229452088450102176a0a9c787129a24e434580810d1220f40a941d383a6292c4528a49144a26e4078875307a5074e6c081d705720af415f82bb09a20e4c07183810692162c52881d30945075e1a5865f03ae28dc06b8cbf149622942f9800b0cc619b47068a41067606746638e5f0b8a3a9c7268795056e21dc0568e7d0e9a32c44aa89d918c60ce43b788070c86365434286471b4228021ccc3990559054e358812b84fa0d02075c553149627d4452806107f20cec03380d5091a167c46880a7027202bc095848d0676019c1c0838304de03ac0a9412b8b3604aa0a9c7a904d104de51c8a490b4a292c4fa8207144a001c4528a41033a16a420f868312da24e43578787026e12ec28d83410d3e0d2412983fb09a2086209bca39144a16a420f80070d06169452588a512da24e43578787148206742a983ff084a28942d28a4b114a16a434183ff083e29040038a3912da24e43578787033a04dc1c084df09a20bd415a413787fe2904103819d0aa61cec0a985870f1a29040ce8137118e29042a9813302421da4466442589e2294418f83850702226c26880b105ea0ada1ffc24714810fe652582530ad60d3c1c1863a85bb110c34842cf936e1792133c52b07fe0d2212fc3fb08020b3a104c9b90bfd081e52182dd1472256c3f98a49108a019c1fc8a49148626e44228a3912b617e43018a250aa6228c2d18a3912b61fcc2fc8425149226e42f288451022105433b88230e4a1bd4319839504be1d044b588df04ce082428a8a5713fe081a1fcca4b114a130c2638a4103961c7c52642dd9486169452580f1149227d44dc8845144a154c452894705ba0fe45218a250b52107a1fcc06707a612ec29f834087a7292452589f5114a290419d8067128e0674422855309960e141c1838105621fec13e826b072e08fc13d87f70ffa076405880ad043a18943ec80b506da0e7c45383d28257019c0a0814b14a20fe409581488997290452588d50c761a7c1a7878b0d61121e268840b11a5109e0e086b704391086398826883a3292c07889471492211401381d11279107e451844088131bd401344038fda1bfc30342cf85aa0b3a089c9d31416102408982d712c50f4e40d813c87970cec2ee43c9876a0e9441a84be877b0c6c2fd43bb8eb2182a1d4c9fb090d0e462c384f0871318d4521432b846207d2193ca4312b6216c521416582ca0dc2183c40307e10b7e3d4827f870209ba130c66917b507f63b4856507b9001e2d28a4b000e0ec445483b5074a290c4a384bf14421d44344868b02aa074425281550b4a001c1da83b1074a290c5258a211152251c25f87510d161a240e887c503fa28e42498a4103df019c19d81350fee02bc2ef41d1949622a452480f113ea1ac431188ef09fd06de525877b14420f4a0d7c8070d2d033626880cd04dd05965218131141d04d61248944824f1fcc44940f1949226e437a897d084d001e00381cb0e3e019c06dc02906762902009c19d0ff9001e00984a5000e004c0ea880281830764134806507c5004e06d8013000e29042d28a4b114a154c52489f5033a0cec07884bb018213fc1a0869f04a6031c0c88795055a1b2426880af072606bc0ec8023024e0b6a078c5a51472292c45285530b5219dc4a5893911be0eec3c640df845a09ba063c0f7018d036e2d28a21149500de19d83a88027001c52085a5149622940ce8a210676018400984bb018212940d78a49015e27d42b5869f0559004e520833b00ce16945258007114a154c00980df1492075440140138aa629040d880070026018419d8067033a00dc1b0856b128a206c13480af092a0e7c15d82b6806f001c0098a410676019c2a980370926237c3fb83ed077602bc05d87ba806f154c0aa85a51482001c2d480130362292c4528061144229244fa80db0102383401b8d810b8e24e41ca86af036e04d45258a21114a03c452483950aa601844fa80db067606741dd81650a6a14e42a9874d1496288449c86af0b0e162c1c480cf03dd05962ca82ad05b6049c51541358a4e07440ec881b015e))) (q (ReplayFast.packedGroup 6 0x7d2334c0071479199e19d8067043918d62c4836e8627292429884b2813f28e41cf809f04dd06c600f819d0362038c2c4823f06de1614189404f809e290a035c06b149518ce18b86f084cb28f40be821f04c909661a582588a7b160429e43458ede0d1451e46259472206c462461d9492241c55b81868c371284520460584d6181436142e185c2322c06b82c918ca318c5538c8c8b1b290416087c880a328e452185fd00a107f61d281fc86df1634525426d948e256c13640c1818228fa16fc36f05bd02de5208195043202dc27641138226291230cca210ea10df63f6837c83e315340f84187830e2922133c3a504cd04860908a4087930ec41e443ff8cd20ffa309c6771411180e30c8a468bc724fc52343f387e6270a22fca4b0bc62c4c1a042cf88be292a049c0cf012504d625881348497201416740918496024226fc3b30e610a8e1518df8868f137c1a342a7854e22522fdc01b002e037a2f7c021003a037a2f2c0490d69177646085ea89b3012c08342258b0a27dc4c387d683ff136411281fe8b6f0fdc01783ec8b4714bc3c6451182aa0d7c2888a46870f0e1c7008e030b8a3744328459f851e178212cc93b04b116362c6823f162e1742095c12b14950e4651c803108250d8e524858114920d8c1c8457b9ce23a9c2db42af89e62a74277408591a615f41544079810a01e4157456986d2279a151cdfb08c60a8a2aec7130c1515560e08a3c844b1e5c38d41638a8a09a20afca45076208920aec15f02c6057428f42258aa6089229fca3d0de61dc229ec0a1050914ce1af88668a5b094c3bd855914810cf6076867706790dfe522855700ce0dfc4634347868e2252295ca3d0fe61c7c2ae45258d32290228dc6b114950b664fa82d88a2b290c297896081e33a9c078450587020f82281c0a1139513d6123830909c113a64de853289cf124c24688b31061137e2d385d91129096663b8a3f147a318c2ec825889b7236c27440f5873e052407a434d948a152c1c183ec842b0d3432a82150b8a374208ac11504dd132e05280a30829114e137851f13b9050e2298142898f380c21c437d86360df414144af86ca0f7a256c33b11a1129e4678590889b2914467842d84de0e4c210c381119910465218537002e00644b443e5944e113407d80cb11990f4e20288d2813f027c3c843cd8bbe1082054c553074a1d32049c0a901250c4e524853107d50a2618982888663154c19843cb8a9a1d321e2c31709a203340bd84bc872329240c08520871328fc2a9806707950dfe55e83ee868f197c51f8c79190228da116c75d045a28fa198c007123628f2191ca3d0a62060435b81c104c90b8e28f805784de134402b42df8696197c64085a711e50b665258a2111520d02166ca3d0e3e1c5a161c5f913721d0214ec77905990a4e663837e851b02bc4f14265864628f212dc09707f109165f887330b6908ee2a68410840f291c45583c483df103c14940df9916323411d8a3d0bb228fc16180de83a32904134856b03360ad20d9c0af1481059603383350c9e04f209bca3d062e1ce2098c7af1485045e51c80a3062e2272078ce5f053902d61a5865f1902169c2d984a7107232c429e83311312191a040c0170032006c19b40658bee1e3a003c007144a0194451884e80cb1a243458065000e0e9452183b1144a12d42528a4b11520742032c065000e0ec434188a90792124c33b8a390aa60ed41d2808103de2902040c49300ce1a2c3448a43128e292407889f5108a26e435883890ff617bc27382d9056209141388385051a0fbc16f81930a1a13ba032c5a51495001e51285a51496001c03284bb114a21c2032c0810aa6075409880b50b4a292c0038081144a154c3678117010216940038a25149602d44528877063e1dec3d281d50aa62904196819d11aa0f8c1c1805f00ca096c1a1411780ce0cd432788a510ee0c7c51480d3022d04c63548a42822f01d409e8147073e045628f80f5870213ca05ac0b50cee28e206dca3912b617e430e40b581da001c3f685a51496020451285531482067445288770b1a18ec51480e30ffa0e141c1868300ce0cec1cf88d10282125428f8427092602c40578003085e07641dc861301b61c7c1034007810212945208081026a28942d28a4b02ca045c19a80670b5222a40038553016a0204520813502ca0cd403380070aa603d4520819d010204d451285a51496059408b833500ce16a42a987510c9e0fb43fb8383015a02bc40d80c103b204f41e6871f043a12b4514875d0b160f4a07aca431b0214bc0308349198e045452083fb08021344040852f0b8a379409a811702ca2fc40d385a5149616a44548e0d1d4e28940038553072e0f942aa8a510c7613ec28f8a2b013a1bb440d80f50b9a207c4338253085a230c6e78e4f0d7104561f687f70706281205aca391296123c26188df016a0fb41c18115148614bc20081371286147c42e8074822b28e44a587f3082a04542fc88230c6604c43c6418782fe13ec26a41178102129404081170a5e154c3c641178b4a292c52180ed02ca019c520867714720cec4688081144a001c2a9819d030e07543f08247043a16742d081b3033a154c2498489022e0c7c2c382e3033a12941c883c709ea13e436b88d304ca0c541a380cc8723294426d83850e2a226c0588120836705041e6822b0721) (q (ReplayFast.packedGroup 6 0x197c06b800b18c63194522800f19e20d445208663197e1bf40de8247061e0cb418080d910ea02a2091c65b0c62291432d85a51496318c0d380d306962f6c5f8830f18ca1d6451085370092291441483ff19622904663825309421984332866d19d2334c65e82e118ee019c2a980070246070427087410ab5048e523847d0146044409182f28eb328fc19a806700511d4e1cf81108c63034c520832f0c61196e0e48c62801f018c0074225844a28f2313c4a509f1155600385548a8f254433b83a68837106c2a344838c4e28f212aca390666120c08541438a7214fa09ec65b148903fe09e8493028503e61cf80f901fd003600a800d04aa096a07bc0f703fd1d36329888e81ef03dc2694741800e291a2e6c01f002e0c2c268809d048e173239fc0d3065e234239cc0d3014d1cc602580490bfd175629881c10ba90e366e8865307191ca63f0880e87c7072c38f83e2828b39b473789ab0a16322c64685fb028a267c51e8763044e28fa391c0a3120500be017806f0281192e4cd8d950c951c6e51f80670aae188a38cc38307c100d601a80030e450896112860a8e2f00e416c4559862e1562380c789102a049a36cc0a30a9d0ede51e816902c226e42f883b687d716ac00441d394920dac29784a503a60fac1c9895c85830b04520425f947e019c36c41bb8aae0e4c12f817b043e064c04681ba8a233654522867d0d0e25dc4034407880e0f4a1ccc31f07310d860de841c82bf0d842888a48819329140af83b1091a019c064837083cf079c33346fd947e31dc2ec86168df717cc4ed4549959a02a22a1c5430a922952211c95108451bce6698ce90cd91bc600b801f112d1b3e13e83fe84b3096432141f5929607d22b3c4bb063e159c16746978b6e09ba2cfc59f054517b651e85ed0f1d13e61c084f9055d19f633e8d951b41196e033855307d916ce1a585b285cb0674172464780ce12343fb462d8a6e149a311ca3f033a1ec230bcc810b4d18360d3834b17e218263358bda8bcb16041e345bb948e07ac4a686168ad327dc11f453b814a202a0e6c1cd12390906120875d1479148e52388a303d5141e42688370c4514066698ce889eb322c64687610eca295a1b6c36d149105163b6814489af331c259ccb1094216ba256c47d148e1abc454893885f31fe450e82f8893b22a442a436d83060db458b860c88a7288444144318c5a009a20bca4309c214dc20887ad04dd0f964258a4087b729141c188c685cb0b9451f433d867a28f2172c55705c904ee6fc84591bf501ce039807b0275090e1fd824287a329146ca88ed0d0d0e9e49b8b1112690dbe37f874086cb292c51088b30ad90d1e1d384a10c8d0cae15d83d0858f06043cb42b7947a060429d423192b6105a0c7c183058d05ce0b9818e841b08bc52a41b59486254451e85f90fda208c20a81df0c560cac436820d046206d43f282b68657290c4a88a3d0bf21fb41db86bf0df61bcc2bb802706550cf62fc85fe864301f40ff417982f21e7a14bc3810a2d05260a485010a0e1eaa023ca430a6e0e94023424386ca0f6a112caf90c1100e625d8038813f007c04f42238bca28f2101c01f004229141d283930702152c46641bf8306060421e41b1876a149c2a58a44835f28f42fc872882fb0584013869682ef0ed41d2869714850516382865b01bd03d62f080030545030e3458a4101862912041c083149503163588982818719dc341804318ee0b840058bdb0696197c6408347197e198c51c85a51d4e292c72f80c3147e1f8407687e717e2091419787331112234465d8cd50b7616a470688b3018a12ec252856d08be39f45248e4d196213d441c89f5198e276419e84a105460ce46e886431bca35fc3238357035d03162d28a4b061e22cc34482fb0b421674076832f11a2152c06187e10fce0314358898306de117c27a8585130e225c07a89cb01c60a5c42940c58a96292418981150ad2161411f40c38cee03b451c830f04862482049ca4b115a054a041c6b113ee117a021ca41048e0cb43f080ed0fce07242d28a4b0d0619dc51c8043018a292429884a502fa1f9c3f082eb0cee28e40628a49037e12940e4832d0d06010c04185a5033a15340768a1310ee06c418f84530ffe07c40a28093015a030c24e8176837f072431981bf1426291a0beca47096622cc51c854d036209bc2568a44818b072419686771472010c34586890106169452587e10fce1b24358890d147206742a6831f0f2a117c268858501c6148c1f24083818a292425285a5149622f4196854d0fc21f9c0e486771472010c0d8867714720bac0628a49094a14c40ce854d0392020c33b8a390d0603b42568a4481071adc28f826f0cce0abc0be820309ae10c402483208087088c02d8147008610a404141bf894a14c42a68953030220cc0d886b705c503162d28a4b117a06742a687e101da1f9c461831f05d61a2434586770d621b2451c89830682291c27a8585044a24ac06681b10a4603140df8269015e26fa0bbc269098205da364ca4b1152054a2e0ca430a6e01242e046c39486251c43446178c2e18f405281068d7b28e4185810a8d731e5447a447388e6206235ac9cd05591a6621c838d871a380a34bc7270d791a16552879c86bb263c4bd898b076d0c8605d835d064115a6524826f0a3e15a21dbca3d0d7e17fa0fac3b703be) (ReplayFast.packedGroup 6 0x22451f4059876601621a2c6b5148105e61f0834482d312ac0bc409382d2024a0bec68b02f90f9e3798a4487c30d2c2ad407980f213c2131c75d0aed087e2ab8804832f110c34940138b52004a067c8b3144218d203cc31f145e0aba009c01300f220bc2d28a4a80f301e45228a41019e290419d8a4500ce004c03c8a25033a1534525877b13ee22cc22f8833090a25f421387fb015a193c3fb40cf8a9a06740e08667043e0cec03384df096a0f842828719084e033c13180ad079a1fdc0cb83e7123d12be1fd84ae842f1a0c07688d080f3004c51e87ed0dfe0edc51282170e3e120c3a285a5149601e43bd86890d8d085e5228a4103aa1c6a03cca4b0ef6020a009ca430a9a1694525877b13ee28844598a4106ca117c24281d5033a08fc19d801312fa1fec41986390796149c51e853900f2085c363871f109501e652080790dd91ece2748526842f1ecc10b826e90971d1420148418316167a41ec05b084d207e1da878c83d3002c0f4476d97b609120b6ca1f02d91c16382876d103d1e063c086f08db7301c36d8c048437016c10d4839831625d2160ccdd0582336a41bc021003e1e8a0c5c18903161e920d1c19f03461e9241ac01700321e8a419ca4b069e15b418f80e2904f292c45d80828bab153425285d4903f238406f45b19afe264c2d886f082db253c0b64523928e148a07fc7ab01fd0dfe1c2837e8cd3192c6ec4611990219a20f3c9b30aed065e0cb81e70c211f4e3bd8a4a88ef331c3e98a408747290c1d1840108ed20664e48740901b374432b480b93a61bc21d4ca47114a0ea2403c3b50a8d201651481148de7242437948038e0a08423c8cd890f2108366fc8dfb0b3e118422c820c8fa727243e947ff939227c2392ccb90e491ff614787a28ff31dd43d147918cbe1e423f8c5c713411fae37f82c28fd30bfc67847e78d5e11d449e47e5948213443ca44dd9482005c26e46c1947a09a436081368bfb292428f85fc8c93290466384a10c911cee39d8e528de7195c3a186f28fb3128442047d3999e1f262508928887332c43bc438d871a10e23e3c23f1091019651e89b9111a1c4c03282708c4f152c31343bd920e24ba01bc03714810ea61d48a4685cf1fb41de42bb8b02028c2f2817f05760b9a132ca3d0a620992062c0c51495119e1da86af08ce24d23ddc2ff0831190e6c486428f630c5c0c08531038220ca3d7c66b10590b3651e87ed05991d366c585b0871b1d341c642438486290a044c55701110c0655283008f5b29044b8852483f728f40e0853703f51e964648a430b8e29123d1c8ed14891e7e3c0868e8d770d2c37e8c6488ef11dc35d47978bb227542e946cb85761b2a281c2bd0a051c5e63b87168f231bcc3c0cd951b390fbe14f8ac107dd125624680a6819f02bc033839f019e1252229c68308a50b1e51e8309058d1cbe14989748463290c013823104d501660ee80588b5b25442d645a3894a152c1d285a285cf0b9c1404623947a26e419e41cb8e3e072c31144e387021394271872e8bfb292425289428b4f292429884a51285013e2fe804e86970d2c2d3898d115e16ca35dc0450d751de64f889290c821dc6250874a8e7710e407a8e00811328fc0338335011119a62d386e5034d191625b83830e75121e2a582ae85a31914168425f947e0cd412f440f804e151a054c0a90cd1100e2018a3c87a70f4c20784d087a70f4c24342cb85961da23b7c3b911ed1d8e30685f28adf29142ef856f04d10a5614a8915122209c20d7c801035d1d662d985d28e9733142e944278a9a109a3a0ca41198e1284392cccf1435069e0d385a7131a22bc4ea4717837632044c686fd18ca2752380ca3d18c6176450a42a78cc20a9a176c6050c1a198c2f982ec8df71c5c52546f39b72265a378cdb913311a3e6dc868e8cff36dc4cc467d910219f232fc8811b45196e403867c8c87201c6d1433999ce0ce2320cce713590b861708cbc8c630b8465f400b85c2002a06bc0d71979183606b8cbe8c0b035c0054345868a19022dec3450c85156e1a28cba86970d2c2de45078696197a0d3c1a70b7907f60fe8a4283a70e940e943478a0e09aa0dac1b514710b7e16f83468623288418845498e4a1c02258c67f0c0912b616f8a1088431c7c40687eb0fd105ce25881db02e50cae00e86f085b30b64525424986562902118c231148505e61248178883711dc256416d94061fc2049c16d012505f60b3817c81cf039c20d4105820a28e21d6c9271495008e07483ad03ba008a133c26714850bce413844084c309845f842a78cc60a9a176c9db05d90a9e37d82ec83d3290466384a10cc906ee0d3865e8367318c164412397e20ffc5ed40999482331c2508500801f29140dd81230592035c0078a41198e07a4250866d19d2334c65e8cbf19620a9c2d28a4514961dec04c8a4b0ef628840d38bf10c1a290452286fd0f4a019c4584099947a14dc0e483a51496288417f854b05f6149c43a856d036602620ddca410d09048e52283a518ca048c32f80d7001610845228c630ab629141798c63037a048c32f80d70016152405482fb05ea16842ce8a41198e06ec3bd8cb1094232f433286f283770d940dd455b8a92292a210c6fd197e198c33685f283d3331c520800b094219920ddc19d148a155c6328c6300ce199c0f4874b0376108435b42f38246))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc03982e900e902ce5218a39148a292425280250bf2254403b81d5066a004403385810aae0ef4395851d07b6075c09e885d04de0e1445986e3032605fc0c380b1043a055405985e711b2249435c41799962318c0bc82ea85df19ac2d5882c85d724a430d42c1906a2102144c2b9051108566bf8a431b2a291465886551bf237ec231845d1232037c47182c104290a366588bf105190b1e1848360851b069c65c8ccf12520b02108c067075e177c42e828c840b03a40728a3901da290c4a880771492154c29884c10b561e3445985be83ff0e9c1cb83b5094d059e5208cc70942164c4fc415781ae14120a8ca430a5e0e941b383fb07b901de03b8a451486168c524414d8f46277a017c02f0af1044e6c4860f1b3a21944e989cf058d03fe5f88cb11afe36246ce85b10f021b9c0ff89d3180e3014147814d0f4901de2d485a5149616ac03b8a390cd620b203bc5a5149616a452484a5154a16ac5228a3901fe28f429881b1004a291c45487c50cf20f3c5204025949228f42988aa5004a01da07fc5a5149616a452484a5154a16ac51c8a41116603fc29881b10f8a19e41e740ff98c605446e78a49148a168c6bf8e7d147228fc6588bd90af632e42d48a41094216945258c770b66055c07f85ab1166091c2ec8bf112a238342a5811319e21fa433b841509860bac2df80a502ce189c4b741698e8e274c0ff82110dcd044e6638d9519622f6428380d70af617cc65c8c770b6627c419c87910a0a0d5c33e8d890cbe1e7c7278a450c92044c0d1866282a332c45ec850701ae15ec2f98a3f0bb232e463b85b313e20ce42d48a410942169452581570a0a0d5c33e8a49148a168c6bf8d890cbe1e7c73e80ff0b5622cc1238bf11c1a12942378e4f0b8a37941028d950d2221640a881ff0f02183c432865909e2002426f85731cea397c4b24151949216040c384470d9503fe5208a4902d229142a58aa5148e160407f82ef123903fe6318a3f148a292452085a5149622cc52382051bca32c45ec857b1972128463b8bf109f2055c6e885d908de39f42d18cc71afe36245ec85071962035c2bd85f30a0a32e44f8833906ae14442218d9507ce2fc42d48e0d0b5616947278c7702a2192408980191bb203fa177c1cf0bbd08165248581065e091c51c89510b4a292c67887e90cee1fcc26584c30c4e208c365813e82a336746bf8e4f0bba21645f88bd9147205446ec8ded0c0a2194330820508c60dcc26387a30cb907fe6bf8d891b3a05420b3c05d005e0fc2050c16702c219d42e14077947a0c2452481810b02134c1b481ff0642028436f82ef050201dc42941578bb227c44fc85d3198d04fe09f815704dd0c865248a3d03020c820a8c99313a61fe4149413f82a204fa0d1ccb117b228e44ba86bb03460a3c3b5864c8cbb1cbc32841139b12044a251ca430bf21c8432e4471947219c425141139b2a36740894211851e068c10841e788e2079c52b46bb996225d441b88350f460b5c35d459398ee164c51f42c78d261e8442c82c6822732c45ec8a3913a6044c0d1825904221dd43fe46bb8eea0c92331cdd90cc51ad6520832f048e007400f83e5153a1eb2354ca170f3e171c38541f583ea28e2351c8cf0d450ce650d877106711a8e1f287a281e317143d080f08b2728f463185d90eb1076e33b8a210b25053e0a786d682d3076c0b446659cbe1b72331c6530c0a21942e286930f42198a163ce53058d198e42c80f08cc3219472786930f420d54102426d877209b232ec71d046113e652484a50b0216cc2da8c630eea27ac29883bc82b739d427c4159980e30141b9815902b6183c432850c8c53183c432838b0ca219546f687a10473395432e8e5f03f208e22e4c309048e0cbc0ba885d06010dce4f586db0b3d0b1e32e83730cc507e672f86a481ff17746f688590c0a219432c84f10012137c2b98e750c52394c3d084c701fe167a012ca490b0228f4298818106c6072418481cf058e07e401284c112621bbc26985c900fa1fba102ce4f1492394c32e870f0ae6137c10283ea8af7141c35d4485949622fc242450d9cbe209433244f98cb215ea10dc33504351256200895c88f7137c1f5445b90b2376435089d309e220d40c580090b3e1a8a22cc4f10cc1115618f871087fb11641a543df87fa11ec1ef444188aa116c52a40ff9072194204fce5f1cea39dc7368e6f0e06398c286873a80f3035424a402d803a027a009c0131492129401686b5116628840098a4903aa29142a985a908821aa4521402d948a154c0098a490d6a12944598a41065a067417f81d50b3a168433380ff014e08bc0168493091202c436b807881ff234427c8067043e147c137831f0b0e0abc115838501fd15de6f285768ccb1a84332466389e2198a330c66100111ad62d28a4a88b31b9430b420d841a000c22c45cf875e173a351c7c309bd0816102846f0cb11a56729862888b337e46fd82a308c211643a445778bba37b442c85770d422194332c4f112ca198e0048e750cc315cc26f437386e61a8a32ec3731ccd196640986a28c53204c73346059be6381a2eecdf10d2915de6f88e068ab7198433245058c0a198a005c00b0cc513c6753865889c73a9c32e44df9d4e18a212bc93304ae24d225aca21149512ae2718a40884f20043f542e585ca28fa203c6710bb90f4e20383d28113) (ReplayFast.packedGroup 6 0x4ec3288373042a08e2050c0a11481039651f8a4101430cd40ea85a9148a152c2d28a4b116628e4521895100ea28f40158025033a1c6c333875d0b561ebc0508139076a21b42d581d5148a1c6c51e854b033a199c3ae8067066a22cc51c8951137217e409f85ab033a2914033833503aa152c459895101da039407487770c9e21d446f80ef03ae10a408f413f88ca10f43c786d50ce2193c411861f03ae04fc0dc8635032104e65218a3d0bf2221c33c842308ca1b543c7411f8f521eb2039c8b31486254451e89b90bf2291c039897f01721bd438e89050ab9036e58b834e813f37b4059811310b221944b286a5013e116205cca4713ea172a03aca450b5616945258a431472254445981c914820f3c07685bf0c9e072452083cf0b4216742a585c907060d3428b812507a6217a015ca45043600ac03a8a39147a200452189510bf205a42d28a4b116607bc252854b028616ac4a885a9126901d60158a391486254410981ee805716ac2d2821b147219d4338802b1cfa33c46bf8bd90a0e1c04306850506a2290c0c98e4f147a1764525880118c62904335832f01da07bc72f862708de12942a58de50286139c3b189db0cb6036c2d0854b094a189c1978067033a075420c80750b3a087405c806d068609bc2c3817304562954108811f05b5036e63b85b308ee362432f879f0b5238346ca82010c6e06b406d872b027e1e340b984fb0bbe121c05783e90271050e51e83b510da009c3c686d5028500ae5208a390cd60cbc07685a5149607bc2d581c3039214c4180859d0b4212942a581b1060a139c3c685df015e211c09c802b07d2121c0a7851e8437290451f81d50e35084e29881c9094a16a40d885ab074d08161f08cce840337446c487911b3a02cc22d857683df16945258a43147229244fb8951116607bc4bd85ab0b52028435888cb0ce2101c43d88f10eed07be2d28a39148629240d7ca4b116627dc2d485ab0e5a02841d6877d0efe232c01382b111de20c20d6ca43147a17e411884a30a7d067e0898864832706bc51e4169947218ac13a416588de393209dc6530d31044e2c78604816737942ee40899afe36246ce8cb117b205a451c4077947a26e451c85f908e2102421e40739486291c2898431064d01c61368a4680df10bc22a821280b3005c41e4053863e0d12028cbd902f21dd46588bd918c60d2c65c8a3d0ef201440cf870480a332c45ec8c63069632e451e8a3902f2200c3bc4025804a29142d18a48804b00942d28a4a804b16a40128a4305de28e2012c5a9004a28e45248077148a01645218071002207c410285df049e0b1a012c025106a006400b8d7f17b2141c658815701ae01dc5f889eb0be619b41e88d95147229245228059148601c467889db1282285c0bc8d891b3a274c3c08e4f1c1a17143498859149211bc73e85a51bca183c432865909e20fac26f86650ae5009601285a5149500962d48a4300b2291403b8a49147201c40ea8a3914860bbc51c8a4300b222a42d58a49094a39f40128dcf17b2141c65881571afe33c41a88e0d00ee00444ad846f1b2a291472780d700ce0cd42d28de50b8a014413d824f01ca0b1c20e8a3d18c60c6c2f989db0a22110c02984e9047606c4273821100ea33142fe828d02aa044c30188e280a7290c51c8a3d0bf201dc19a8a4500ce01642ab8a41033a01bc1724051949201dc52280110b3a168419a80671472290c02c85ab094a00942ab85df03e21e3451e85390a5217e402880ed0ce229040ce82e5092e01ba028ca49002229142ef833500ce129452185570c9e03bc1a682db03ae059403a8269023e09bc2b0819302fe014410e805304520de452a837709ed01c64548879076a1294198406f843a128c131402580b222a451c8a430b5602841778a49094a016445480771472290c52285a500e616842ce802509ce122432783b510da06c4076867103e209ac2948089048e290202cca49148a168c02c405f948a0e0c1d0829e80b306b42d48a391486016405982ef147219dc5108077148a193c522805f0f7601bc403837080b3290c51c82ef19e22f642838cb101ae01dc05989eb17e217cc4ed8dd1106a36540ab8d7f06a21a1c2218a491c1a290c522805f0032291c2ab846f1c9e28e473e84a503aa16942d580250b4216742fc805900020e0c2e783af06c616dc14f88b7047605e46f2864f00e202840898671043609ac24f80f480b329142d28cf10a0e32c406b89eb17e217cc4ed8335106a36540ab83510d0e110c00885810aae11bc42e805904d21bbc6f281cf060205e418181131bf237ec09d84610dae295438a823303dd02ce52480b30b462912089c3e70225015e010822d00ad02ce05981ad8b4a292a059c5a9147202cc1778a42830f292429785fc8167291405985a3149104f62168a44816702cc2d28a4b148e290c5108a45147219dc327807281df2914072885d0bbe0f6a059ca4900ee290c2d28a4b148e291451c84a503aa16ac2d0859d004a01cc27384890c9e0ed443681b1125a03b433881f10a52009c0448247148102260ea823b0bf229242528335148a019c2c0855706020c6c18188610dae022418d818304e60cf43ca81ad04021742044c4d501de022416a853d0f35022619a80670aae064c044821d0daa098a039c073048e2902039c077066a29140338a490b02)) (q (ReplayFast.packedGroup 6 0x21d4023863e80ab18d41ff8bf100a2091c22684a713d6193c2de89f907ce0102023c7b3031d01065228dd11cfa29042508e5f13f2268c6ec85a300a900be522854b005618e429b802f09761e32017ca4b0b5222cc02980250106022400a8a410c6a00ac5228a47147219dc31c85750082193c5228a41048e00ba020c08300a629040ba802b0a6e29142a58203148e18e402384d1048e0102044c053002a16a45208175005614dc522854b0406291c51c8677149618e445982530f121e2c2e1804709a201042c2808909761e32044c02b148a00542d48a4b0f1222cc51c86770f16170c5208a47008e094c2a586390d3e01b2020ca451482272c281809b089a04f42c5858702f6138414483190ed20f644668041070609a2041ca39002a16a433b802b1496014c0128a411166252c52282030106022402980150b5200ac1018639148a152c04184bb0a6e1e32044c089005628e452585a9002a29140298025147a12ec054867710421fcc38f824b0a5625f44bd839512d6252c4fa89d704fa17b40d481ab0eb61d543ab83bf03be07d44d382950b1a1f2c1bd838f03420fcc3ea84a8811318d4028824703fd020e0158a39149622cc5228677129600944fa8a4106821a7c12983e503fd014e522801500a6292c3bd8a3905ea0bf42d5802b0c720d9452085a30a962924316852701b628f4274871f0dfe1dcc03a4053947e00ac0298a490a5e1534252802b03aa18e42934053949616ac51c80150ef600ac4fb845f0a9a12ec4bd863903aa0f2c2938a3d0a721bfc0418a4b0ef627dc22f897b12fa19bc39386bf104e17ac52080630162067419d805281071dcc17a8075148101de1da83ab08a501be52588b912f60b3a028c0170d6900562d58014806b155c31d4023851e0cda00aca45147200d42d4837517e2252c7068cf1149600ac2e38e7d0b460e942a58a491c9a2904197803b0406005425d897b12fa1e344f98537072a20841cb8a3d004628e44a5807503521b12011c2470ece217c05880ad03fe164418f828f00322764028807707860c6c1fa81250601005651c80350b520dd401582031b2a29042d0803b065e331c52585a3149227d4726854b074a39f42e38bf11296383445285c519e22f64283845f0d3e094c00a8a3d18c61c042ec876305da276c343806f006a00ac2d18a49149627d4452845f04a6290434f85a9004501be658828d119e137403689090b2207fc4f58a17091203b41a98de5060219243488303061a362c37488590a1a1e043704023947200ac1018a41065e152c1d2894b119e137403681ff0726008c02e80ed00be0c040788277015e074200ac02b14820e9400a40519b2a2f642838cb102ae36041a8868701ae318c2f989db1282285c2e28e5f005628e46f2869110b21a84278800909be15cc73a896510ca183c33f89a300a205e42d986db18ee0dfc3b74035805600d42d18a44807728fc0ce825e806b29042d48e0d1ba233c472f8a4b00562f642838a391c9a04e45228d950b8e00d465884a101ae39f41d285a1002a318c38085f3054e32e44ed86870886331c667892907ce02cc02a88591bb2268c37487af12c62fc401d85bc806b29245208a4700de28f401a8bf10272176472685a91c1a37446ca802b148a171c6788bd90a0e29245238a4100de1c041768687088628e40c98d810ec6276c4a086570166216463185a11cfa397c02a8dd9134611dc1a9803b8b3a022201ac5a912da292c459802b148e28e43358473110600ec40081390bb239347068dd11b2a29142e38cf117b2141c5248a4100de1c0417686870886064c6c0876313b6250432b80b310b2318c2a583a51cfa397c02a8dd9134611dc2d98c77033a075401a8667041e1d7408f86d50bd901be52285a10a9600ac1d28a4b116627dc1978a390a6e072407f859d00721e340778253075a1a7c0d780af0732011c46e885f09ca04f416282cb119901b61f2844c80ab39345248de5013d00d62d0854b048e0cbc73e8e4d1492292c0ce81d500ce01bc3338de50b3a00d46fc820d08ba08ac11987ac806b183c43289650d4a13c41f584df0ae639d47368e6f0e061664284808d0a1600d43d6806d00aa08bc33984890f2500562a581c703921724316801510e901d652589f710021bfc4658083048e01d42034139948228fc0ce8a4504bd047e52588cb0076020a07fc3a50a6e072401c872c81e3290412382b304ee0c02077c3a50a96071c43a862c81d315b431640db9496288424240639496036c2e8402b8056091c520402b948a290c031802b147219dc5248951042628e42d4802b0b4a292c5218951116619dc51085bf00c600943bd8365036a1cac2a5878c80c7291452185a5149600ac51085a9147219dc32788b312a216fc0748a41019e00be2a588cf105e290417f85a107ca00bc2ce826f0702075c30a806307a603f442f8487015e21d2074ca390056290c2d28a4b144216a43c58789081d016600d805881cb167c30740a193de26d417c40899bca056203ac62b00e702c41ce839a805729146788d7f17b2141c0158cb102ae0d4406b807518c60d2c2f989db0cb636544a08a3d01ca176465c80a118ee16cc21c86a914721694525802500e616a47068a430b561ebc5f880ff011202cc66386490346376c73e8de5022621941c58bd9147237b40788dd10c52) (q (ReplayFast.packedGroup 6 0x33c42de8a2110222f6a0e3ca410942331c65881bb01ae02640e3408b947a14dc11140878116021c44241df80260052007ca431b02171c00786868077069c51f8c770bb200ea0edc95104a9074623e8550838f069c392410790621f9c08341c38a3204420dcc14b08f204420ccc54d097206620dbc24d130106a650d861a824332c40dd80d70e2e17cc63b8a3f147a318c2ec89d50241064e06a8475021505ce5248a3d06c61b02006c571001905b6051831d0afe0a1a0a4c233032504164e3804681ef36541f34047901625dc023405581061d0c02a40e998ee05b451f40db813e05cc004c5ab001101d64e38073827625dc4e040258e1a290a009c5a9002600940e480f703721dec5108a451166152c1d280e88027169407b8013147e06e451e882901a61fb438f877b1442009403a88a9036e21dc2b6831f148a168c1d2854b14921e3406d86ff12fa14e429a87a70ff6100c3988a410eba1cfc19785a1022a01cc0d087730352052447d874e80e729044fd87ed0ef6288437f86c905e218bc123807280eb03dc0098a3f037228f441480d30fda1c7c3bd8a21004a291c23e8105076a29142d1854b1492028c06d8a410e7e22cc19785a10ad215b43c685390a6a1e9c20181a90eba01d408a81c30d7904160128a4708fa03dc0098a3f037228f441487ed0e3e1dec5108a450b460e942a58a490146036c37f8a410e7e22cc2b485a10ada260c3c6897d0a7214d43d387fb08061cc41d3875d0d3a045408281c3829206862768487032a09fa046c9410e0e37944058125011a06820dcca410d09068e51e89b10eb6182a0c7c34902aa078a0b6ca3d18c61e5a08ac147008a100447e40f78b4a292a077c0ef1cbe1be2067c2030b21009652185ab004a291c06780f711520454524820702da21bc2d280c482db009407b8115148629241038a471152033c2d586190d1616940624115819e03dc3bd8025148e22a44fd8a43128e16ac0098a3f1482291420f84a50e7e04fc1da85a510ee0c7c2a581150f1a000c29882cd075104fe20f873f094a22a44a384bf09261ce42a5823f022903de2d28a4a819f2904342403b93aa053a016ca490a62060407b825c804b00ec18785a5148606e40e1877b05fe22cc2d580c306ca0724522854b004a14c40d885470fb624ac0168a410c4e045413780cf062500962d581b91166290c01d81c30186176c6ca8a4512d6259c249830f1cbe16940098c77105e2fc438b815903761ccc3bd82ff1afe383451f8a491c9a05b44c180631482331c3b1897d140e23c439c873f0b4219b427a8de513b200943bd88b300c6281c52089f7047e05b452283650e3e1fb44dc80a3077e109c1b7804b0be2010435580c50902052413d848709da066c0c7402598ca275440c865b004a0bc424c40259ba2009416f8bdb027e103a01dca45002628fc52185ab0372070c2d281c714921dec2528a41147a0a643f6871f105e22cc2a5873f0346254433b81db0bf2130c2478421102e1ce44b3803b022a27b411f41a397b635fc0098c77148606e40e1882f17e21c5c0ac8c6313aa054451f8a3d0bb2013c33687331032196c52085ab0b4a071c5248e4f0ef6068c16f8cc6838f28f414c87ed0e3e1dec45980db1306018c37f897d140e120c3fd83bf0bb5045642481148387290434241a3894a11bc6bf86431cbe06e42d58e0d148a36546f280251ba227ec2e2823f1092068a0d6c1ad147906e62d28a4a836b03f434b41af97e21c5c63b8a3f048a081439e89a8835b17dc1dd41a39cbe29146ca873f0e0e1e8c6f2880b034506ae2bd871717b616b45f841a38106183c0d0c86501cb2164072418b91522742009c0130d0a29020bdc9f30846170a012c94107ce1c1c044817b10b220d40c5802501c9067e32b8d951281064e115826e831f0e0c1e6417b811a21644e0819f01cb259432c80e482f3288436740e58166039423d41738166137a0b2c0b301de059437c416992ca02ca005c2e100150566318800a82af03fc318415181e218c20a7c7ff0f921d2c3204143906e20d416b41258c1e044c2e28124827f19dc31588b5053904ee3a6866880a7171402940158b4a005209cc3a50c5904b638389d3137504966e889c0811b379404641218ffe0ce208fc4ad0526362c15540578032007402b40ff8a0e0ff42bd40f18e2e06ec30840ef9cee28d2072ce7509c502ce73a8a348163362c32f409f9cfa13c204dca170bb9023634785dc8113110c2ee4083942e1a4202ac68f0d21014e3478692809f27243ef40478c961bc2020c4d9147100ee0f38a3c806f054440e402d802e00b2019c3ef148900960728864802b00545258a21004900be6458c8d047a165a015ca4b13d2281c27f4025804a290401d8a44804b020c6e88a39002a16a433b802b149618e40298025148212845ec85071962035c04c8cc7116638340ab8a451b2a080c2a5802f147a318c3808cb9199e1d041ab8511088601540418dd100a62f642838cb101ae009400a85a90132055c017870119721d041ab85110886331c6678a3d0e3e28e43f98a450a9600ac2e382031b2a291c33b8a4b0c7229044598e0d04a61e243c585c31b02250432b80410b26067419d82ff0b4201440ea86670eba1e3c2f6804f04fa00cc0008047015e217c12481210b220e4c24483d90aca04b401b4047947a) (ReplayFast.packedGroup 6 0xa5a03fc22b00fd08c6249896d014d08964fc80290ba50796389822482cf28f463182c90dfa28fc2ec8c770b661ffc0b340b597e21ccc05a41e1948a0ebc1ed416983be0cec450819d03c2079410e409f8d4205a4004407f80fe112a004c0090b4a027a117c3b1076a24d20f1c1e31495039623a80e483a7074c00a40e9803203a20c9c1931471015602a8a44845b1624431403d807a0052086c013021908a6009882a80e701cc5224105820a291203ac075148905c600985cc82df077c0b8816f0f7e161410841a9996206a2004c2290011004e00980148457004c00a42298b4a137a113ca4b0f16175a079c0f3149501ee03d8a4a82f305e4525407780ee292a01ac035149502e605c8a4a8447114c525421b8a92292a10ac53b1495084e1b68a4a8423159c525420f9166292a106c8b31495081e20d8a4a840b127452541ff8a5a292a0fac311149507b64c38a4a83d7239c52541cf905e292a0e5c64f149507163a88a4a8387126452541b78562292a0d8ca07149506ae45f8a4a833f25ec525418f85ee292a0c5ca0d149505ee3c58a4a82e722a4525415d93de292a0aac97d1495053e3c48a4a8297270409b4145865e288a09fca450a9616841c083d3119903ce34188a901e504de6f285c5135d025604a8a188237206c3a9410b827a03a600b801b0b21039623e8a430d5e1f9c3db893880ff025403f408b948611f418b808a81bf318c0d38cb118ee27543ff89f901d2331a06ec1a104de040c4c240c1947e0e2419d80c081b70cec0ce854d002a077c2ef80670c8a036c0ec8269079a08740308561147a1d74521804b039626e43c784250449036e32280c081b3162406d40c3947a1fcc19e40bf80ca360205dc27d149500ee51e8a3f0bb231dc631803b19e21a0c33b8bf117b61ccc256403b947a28fc2ec8c6305921bf463b803b029e2fc430485b28117140c20b407d84a6233a03dc07906220e8a038c6450ad500be00b801d003e0332016ca43074a1e1a014c5ab002a291410085a500f600a451f85d9147a072400983090b5200b40148a3f0bb200bc038807b147a16a452581c913ea13fc25d854b0272018c045402d9492060409b80bb0b0a096c03e802c817700bc0148a3f0bb228f40e4830914920adc5218947149601c41a787290d0a2902045ca431496251c3948685148101ee451802e80e301c42d28a4a80e300a451f85d9147a0724009802f061217bc2fd8a41048e01c42c289f5019a292400f813704b600b2038ca410116290c0178029147e176451e8c8d191601c41da83b10ea2062c4a388a90e7e1a1424d80c30e5225fc09f8a4880e3290412380130116290c0148a3f0bb228f40178309191a322c3b087650dd61bdc45280bb01a601c41dc807b0b3a1b6423c820480f7176451e81eb017220fc52486270ebd01c66468c8b005228fc3b28761005e022c52180bb00e100b6260802c80e300a451f86f7005e1bac1dc88a50bb228f4184859d0b4201c4017859d0a9622945208247005228fc2ec8a3d00260c246468c8b014600f436c8845040a01ec00f84050702126c1fb81c5023501c6291823700e2178c0aa80a5021629240ae85a6817725644ab8434811700a451f85d9147a0724009802f06121bdc2f785fb0a6e012404583a5056e0a9452485a50a96292c01c89f5114a07d452080e5017e160c36685c10a1e05543af80cd013a1884222873704a218f42dd80dd01b2146443a80ba817f00bc1d288a5005228fc2ec8a3d03920c2415b8a4913ea14dc01c8049054a004c2f785fb01be03940148a3f0bb228f40e48309056e292401789f5074a012429b8c8d1916007c1fd84af017e126a06fc75f019a037c222857f0afa0f7c10240bb81760aba072c02f074a22940148a3f0bb228f40e48309056e29244fa85370072012415286eb0dee253423e80df04e21d7c1fd80be81bf2924421867b0c4102fe452897f031d01ee06f8050807b028c0098a3d061229241b18581036e073c360402f948e00540098029147e176451e8309005e120423c820114821b64102402f805228fc52380150146004c2ec8a3d061202fc0148a3f148e00bc00a85d9147a17bc100807b0b5200a451f8a47040229042ec8a3d002a167400983090db2081405180d30372005401e80d3005228fc0ff8a470b4a080452085d9147a16740e4801306121b64102840d094218cc72680a31ba2322c02481ed03ca35fc14189011bca331c0a588af002a004c658800b028a17ec2f782a305c2397c0728b090e521a12072ce0d035617cc33686d31436196c16e80e510ca067c307414b8682158c4bd897d036205ec0a583c080f7290c29b804902e6005452180490a6e028c009830900f618e41ea41738a1e291205fca4912f206dc127817280f710cc05f87d700f6070a01ec5a5149500be02880150402004c0148a3f0bb228f41848a4714821b6411e8c8d1916090401785a10e6900be0148a3f191a322c12085d9147a291c00a82011482004c18486d902ea167406f80a3047a1684017844108a20d6c28c8091007a06e2102c5d9147a16840174201848e29020ffc8b30b4a292a0fac247148107564598a4a805307541138a3d0bb2291419a8067005103ce4278a4480ff113c018807f01e507be3c88657028627e20f3c55f096106a63ff81a883c7069c369892913f2)))) (q (q (ReplayFast.packedGroup 6 0x21940f18965003500d6031827f0069019e26887e50f5a149415a80eb00c601bc057816f02aa02ec3fd85df04f2072c1ed80a880c3291c4a3827b0172242c3768a4500ce001c2aa821d147a1adc2d481750702021424981cb127a1a2c344886d00c1021600a8a4500ce153419d87f703c202bc2b7406184fa04aa02dca45002a010c524800d1486077c10a8a41048e021400a8067148206742a680431492091c0068a43042a0cec0ea82770306023c00a8277001a290c00b81d50086292410a8a41048e016c1c0819d015e026c14d86450332018204dc01500ce29040ce854d00862924123800d1486077c10a833b03aa09dc4e582b5050e28f431a831b07c605ec0a783b7090609ac00081d901821d74333408f8c8e1fdc156839b0926072c31a827301da19dc34487dd029e1f3401380e5020e01040b485f50bfd0216185828280c3206c06d405b802a29040ce854d0676077c26883c50fca1eb42928287050a0aa403180af0636023c1db80bb000207643338a4480870054520833b002e077c09a8a450aa6010c52380a30b020164313819d094a147c268826f043e13bc0bf83c70b0e162c1c1828105c60a8440d831d0292267202cc01500ce290419d800d148609dc05682170549010e52280150aaa001c1328a410676005c313819d048e1eb200dc12d02b5005e2d48059002a29140ea801b001a290c00b821504ee0c2c06987bb03b6072c235868900861f443f187b5004e28f402586f50411016600681cf1485006e00a8146802f003452180170b52073a00bc015198e077c6588a410942156c0068d7f049a318c16480d7013219b452481350036005c1918835148609dc5f8814700b6071c0d38de50cb601645228d95000e072c24689411ba219dc7068657013623e4112870704c2092202cc015148205040f0881a801b29040064039802a11f429a83d70b36176a006c015001a094c0ef8277067600e452380a308fa15340ce81d5148a080c1d2806700c2005c00c804503f6051c02c80e904b61a343dc81150802042c1f184910a8208d411983d90a7214d42b280850c0d018600a8a4500ce080c0ce854d03be028c030833b04a602a43d684d1096e07841c1864500be05b424882af0b0e02ac1458768807305cc0068039002a01845228203000e07ec054c015033a0cec12987ad0a4a01f4057816f04d100e625b80a914890036522820d002a031c0ef80cb001a0e9451e853703820a6452381fb007209dc2ba82470789032e0038a4701960074071832d048e0642071c1d504ee18d411f858503a5032e0638277065a07540718015000e291c23e80a3018e005c18580ca81c7134412385a30f2a018c52440cb802a034c2a840c783aa15340ce801f002a09dc31a80e3018e12ec23e8297148d031e00a827701c6031c25d829704ea16140f684490206032c275401f803e006c5248367030d077600a8a45074a152c067813d091212442b2849481a300540ee80d0805f005418582ff048e00bc30042a583961fda14fc3bf0c0d0a764058052844f1694113416f8b4a05ba079c5a501e5042e2d2810a83c716940f1407b8b4a01ea046c5a5011905e62d281788057169401540778b4a01da01ac5a5006901be2d2806e814316940508a4a80c7169403140b98b4a02e20adc5a502b503162d280c48447169411142998b4a1bea10dc5a5043508562d282148427169410942118b4a0842107c5a5041d0a5e2d282d8841b169410642078b4a081a102c5a504090a562d2835d1495024e2d2809285271694364415f8b4a057c52541ff8b4a07fa095c5a502550a3e2d2845e851b169416741f58b4a07d20a9c5a502a503ae2d280ea83db16940f641eb8b4a07aa0e7c5a5039d0a262d2880f1495072e2d281ca838b16940e241c38b4a070a0dbc5a5036d09fe2d28563149509f62d2851a80d7169403540bb8b4a02ea0d8c5a5036106ae2d281aa833f16940cf418f8b4a063a0eac5a503a9062e2d2818a82f716940bd41738b4a05ca0aec5a502b905562d2815484f7169443542778b4a12d213ac5a50681053e2d2814e84e316943e9426d807a290a088c111148d098e6f2826080a7014c04442259962290466384a1044907e63b68a38835b29146ca81f8831b0bfc6784189831228f44dc871f031a06b4032818306f900de4a68947006d050e658813b02862702130c1250582183a0b2c9e10d4a0594004425f9b2a271a12ecd9507cd07e65218d810fe103be34a81f901de002212dc40b00ba12241fa4251814e1342127c96503e221920dac4f309b606d41fb4143828616ba0fbc49301d107c62e289fc837b3794041418183020c5c44f83f8832f028c1b5849512dd052e2e281968223373c0a540bd81da19dc3a7403d814611f408840118d5e252c2dc400d802a077c5248a3d002200f42b8800d017900f600a8a4903ee290c01e824f147a06f42d581f100860ed40e2424f947a175452441bd947a06f400a879d148102f651e8a49030200540f886c1017a148201ec03d148d093600a87b11491092e004870301650926432847f013d020e041809b0b8a2032122c5a91c19027e7278a491cbe11bc04f40899ba2379404442419482331c3ec423d8b6609844ea423b9482331c01485d3094227e2112c6d30449042e52281cb021508e640480f50da108de52284d107a6) (q (ReplayFast.packedGroup 6 0x94658800718ee0b8451f8a3d0bb217cc0058e0d1b2a37942e281cf17e2048406f83570a220f9c484802a800b005411580310146009418582ff02e2007c00a859d045616040518277003600c40028247021a0bfc185801702e607142ed83b5148a04fc1188412803f290c00f81d080630aec00a4005800a01645224005802a08ac13b8a3d000e28fc12380a3061600c44b78475000a160400b82ff0722086c03d8a448063189c5224005802a08ac2c080a3094a00940038a3f147a1c7c00b817304ee05ec185803508ea00dc40a8127031e089c12380e102e2010401882e707220ef40c180050a72079201bc015006a08ac12385e500b2291201ace0d02c205ac11584a11962001c63b82e118c60b2451f8a3d0bb2185c2f9800b04ee29146ca8cc70da6286c1ab8511006a0bcc2d18a42806b08ac2508cb1000e31dc1708c63059228fc51e85d90c2e17cc66386d31436005c2e28de5004a2fc401a801517e2189c399822b0b02028c0038a3f147a1764631801702e631dc66384b305fe091c0b8810d17b6179401b82510b4a130c525403581be02c4082802b80aa07c41244025948a129400b801b045605cc13b854b109e005418582010b461e3452184cd09920854141401b802e006c344868b02e609dc3f08152803700540038c77045632c400582e118c60b2451f8a3d0bb2185c2f9823d03520d5c01d867d0d061ccc5f8867717b6006c26b8a408037005c058825f0036014c0f885a91c1a092200dc0471489005e5208057002e006c02c8a4480370054027858b0b0e00940a7817b04a6015c02180350036004c523802b0c4e2912015c39f0f9e291401583b5004e290c297836b032e0d2418a831d0ed100ae00a831f148a053c0bd81d504ee016c00a81d5000e28fc38f8277033e01bc015815d1322265421e860700960efc07280bd1265016e05d87fb1266016c4c78295076e012c0d281770261016e0ea8007147e1c7c13b802b045a05744c88995053d016600a80d50c4e01e4246814504dd013e00a8057009e0e7c3138a44809f00545238013004a094c02c8015002e006c01a84a103aa001c51f804300262fc409085d901be331c02b80250f9e31dc38f830b002a133c0c18253094a1284523858101460a1c19586d90572013c31181dd1485013e00a8253148e0cac3d180f102b2054463189d5009e0d5c33e8cb11bca1ccc6e88bdb032612cc70680b101ee06f402d818d0fc2095419982891485016e00a8bdb0f46397c63187331ba2047c03981251bda219402d838b02ca37e46fd838d1226246405f832480b30c2c3914025848e010c02c84cd0306075413b8063031606c40128015003607540038a3f0086004c523858101460c6c14382b90db2129401a871f04ee16742d487d100c2012c0d187f50522095c2a1881e80c300543e880d306360a1c3f982771462043c233813f01f1009600a804300b213340ea827700c606c42528035000e28fc00d8a470b02028c17f830b0b3a05c411485a9021a0ae40128015098a09dc0ea8635094a028c0038a3f0d161a2413e828f132206fc02587b503422912012c025002a060c0ea8007147e1c7c051827702ba26440df860700960efc2ed8107076a04c2012c28f131606fc02581b90a861e3431c84670049016e00a8e5f148e27941c581650f42383423a80d5148a00c406e4059802a004c523830b04021c8a02bc01503aa010c0098a470b02028c13b86cb04a61294031831f10922912021c015148e160400d80a3008605fc1738035000e28fc38f8277094a13ec02b861d1486120c02c8a4504e21e643e34059802a291c2c080a30086091c36540438942001c63b801717e2054451f801b0bb203c401a8c6313aa013c0ac8dd110320d5c00980df0cfa0164044804280b336541f34043802a001c51f801b0bb2331c63b801717e200d463189d50086004c65885d30942037c3f98de50e3e291c2c0805912c6063418582470e46060c2d48e0d0492183c15180f5028e1d540f9848304d9016600a8e4f1bca374402c83550492027c706805b1bda279415180791489016e6ca807480b33744523860f0226118c09d8a4503a635fa021c015000e31dc00b8bf101e205640a88a3f0036176401a8c6313aa013c40c8357198e1ccc6e88bdb05be19f411584b301ee022400a801717e2001c63b8733006a318c51f801b0bb22f6c16f8e4f148e028c6e88a451b2a189c4e38075073e098c1aa804300b20c2c39f8333029901666f28ded070e027a021c01501aa38341244035802a291c00982fb0c65006e5208015148e28f42c080a30456060200bc01504ee0c2c34180130b52291c2c080a3039e088c4b68a43076a081c297836b05a614543c280fb05f60252006c96d03aa001c51f868104ee248c4368178800f003452180070b52073a003c01500862924520833b03aa003452182770a9a06740308a45002a016c2c281df0afa15fc0038015148206742a680431492091c0068a4303be085419d8017038215640ba87ad148a0e043338085092212241104007947a001c6e880431492005c02c89d9001a35fc6638cb1148212842ad8bf10376035c04c866d18c6071c32d8de5033a397c1238e4d0676075452182771b2a250403380151b2a1ccc0ef8cb1004220dc1c080c90546020c32b80351c1a2164307817b029e) (ReplayFast.packedGroup 6 0x452185c719620b8404c8cc718c60b2437e86d3143636043218d950e0e202c0f483570cfa0a746f28e4d06aa397c524801f001209ec23e80a30406075413c80190422161c2c5802f002a09c41298a4109a205b4521847d01460e942228437087e099c1ac80910dda1eac134826f002e15147068315091a1e4a004ce4d06aa290c51e871f04e229045248dd10e1237b400580030012005405182791bf20a8c2cf842b0bd20244299831b02c5002600487cf0bd1000e00a8a4308fa000c0168009087637e200cc54b0002290c1d2825300d9002e00a8a4308fa028c101802f1481000600a800718ee07a41388cb105c2026452084a1198e004451e8c6305921bf43698a1b06ae28fc2ec800d0e662fc406f867d0e3e053c0bd8253000a39345248277004e08544dc8e5f00021a2c0c2817d0be229146ca80690d66083c2a581cb001629140028a4904ee251c422884f0d860c1c448400b9ba20f9c2f0808900320ec41d28e0d102235fc42c8bdb0016044c0048de51bd9006600a8a450396152c6ca8a49147a26e43998bf10e3e17646318cc7148239340eb83f107da379430783550032291407483c309561e3200ccd7f0e0e00246f689c1028620d45ed84d106161e0c0614001829e05ec0028a4900d609f405d81b70042001452480bb036e05ec13e814f00d6009c13b800104f6251c14688ef0b5224f2000c17b029e0014524827d001a29046ca80bb036e01ac0038c7703d209c465882e1013212846638011147a318c16486fd0da6286c1ab8a3f0bb22fc406f867d04a6393413b8dd107ce02240008a4504ee1f840e5400180320054522854b070a292441d8001147a26e41d8807901ce23342b784b903361ef4277822d01fa16142688189097a1cdc10940199c1a21646f280151b2a09c40088007147e28f42ec800d0e6629042508bf101be31dc65882e10132331c63182c90dfa1b4c50d83e702f6053c035827710222f6c2d78075022637b40bd814f004e0014524827d068e02ec0db8e5f000e28fc0088a3d0e3e09dc7068865003237e46fd89190d361f340324021948e09ec14688eb0bc5002600a8e4d149227944b280ef0d4a1e840048e0d016601e44cf40198f420592006c01902f6053c0fa801902f6053c01382230032004451e8a450a96003400a817b029e006401380051492001c51f8011147a079c0cf8a4507621a0c0d58277148e1f6c0db8385042a0c2c5208253004204740c9402187da00cc245846d08d201fc2bf804d07a61e0a00cc00514920064523827b1cbe001c63b81e904e232c41708099148212846638011147a318c16486fd0da6286c1ab8d810cb6373c2e28de505ba05cc5218a3f1c9a09dc0d681f106aa080c00f816717b60144295894b06ea008c42b401f948629142e38d95148e17146f28dcf1b021c243838ded13ca03bc4b281110d4a38340048081016601444ec4019802a09c45208a43003e006401080a3061615141298087002a0c2c5208253004a00fc015832f148100ae29280af026604bc03b834d04d1009600a8a4105fe0cbc01e81190a49007e00a8a4308fa0c2c52283a5003e090c1cf801505fe00f200fc015148a09c452182530616011400a8a4308fa028c520854f040609bc26880cd0dda02b40b6839b08ae10ec194833f03f9004600885a9003e0ed4111401f802216a40e78015003e291c52180490f8211f429b825304e20c5c52084e1148a022c287843b0dd9007e00a80110d0616a4520814f02f609c41298277038603cc522801f0f821114045401f802a05ec00886830b5209dc0a78d95038629140078a43009209c418b8245000e31dc65882e1013229042508cc7000a39346e7896d06ea397c1038bdb082203fc3698a1b035a052c42c81f110ca03bc4b281370d4a1c2400489290166063408489d8802316a40a7817b000a292413b80111486009c00f817304f6251c49e81eb033e06dc477828c803f00541388317000a29240088a43042a07fc0038c7703d232c41708099148212846638bf101e21b4c50d83571afe196c0bd814f0e6616a41228e4d04ee374472f840f17b607e45228d9504b208944a081ef0e0e022442c801b9c9a29246f2826310ca03bc4b282390d4a092a008c01504e20c5c2d48a41029e05ec129827702ea004452283a5041e204400d84e103fe291c05280970202252c1e6815f0d99006e00a817b029e16a40088277148229141078811074a080c0ba8049062e006c00a8011148229141d286770b5209dc10284930e7e033a00dca47014611f43e0835f023500460038c7703d209c465882e1013229042508cc717e203c43698a1b06ae09140028e4d03f2045c1128a471b9e19f412e814b10b2005c00a8a450a960e9410180051492045c523827b02e629040ba8049062e16a40a7825304ee0e7c00d849314e6007c00a82770c2602740088396803f0e4c356805f127224f440d87fb041613f200dc01504060e7c52283a5148203a406784d110a202b4312839b02520d3200bce5f1482006400e807d13b21a8412780d8800b0054522822b000a0c5c00b817304ee29040ba86270036007c42783af0792177c076856b012e08c44b7401f800a29142a584a50a621e3200dc54b07660732005c01517e202d43838142800b29040028a430b462912002c5a9002e00146e7822b0942))) (q (ReplayFast.packedGroup 5 0x83c31a800718ee07a4663800b1afe1ccc0048d951c9a16a433b86830d161a247068bdb03f206bc14980c501fe055c04c8dd1044a19b42508707143614441f3808910b2091c467800d87ce006a005c051002a29140688005149200040018a4104ee083c31a800b0146152c1d28009027a1a3408540099486291406880030002080c004801d1482038c0054009802a290c00180090cee03b423e839f0781002600a80030146290c23e8a4500020014524827701a20754031831f0406002400a8a430406291406880051492000413b81d500c60c7c005854b074a000c520847d05720afc15e876709a2033c1c9804504b6124401c86728013003425b830b00110036520856b0432066c13480af10bd002e520819500e2233a004c0151482091c17f8051016e1542001c277148e05cc0028a4900020a5c0aa80930ff6018c13d800b000600145248a471482128413b8173148a000414b815501261fec427854b0976331c6e7800718ee07c400481ad045632c4170809914361b4c014878d0c2e14dc0d9400b9486178c47485a90bb5000e0028a490002291c14b84bb148a152c0048003039204e2001c015000a393452385c51b9e37946ca8a45001e0b741aa822b1cbe000c00f4009802a000413b80051492291c1018a4501a205cc14b815501261fec427854b00c60c7c25d8a4104f6072c2f1890b0dda06d425383830ad5000e6588007147e28f42ec8a410942000413b81670246037a000c01504e22904250800718ee32c41708099198e004451e8c6305921bf43698a1b147e17640068bf101be00046c0864303d20d5c33e8d950e0e290c52285c7053a202c00480bb04a600147268a49002e028c23e8003002a290c5228a410e12374413d806f06160bfc197873f063e080c2ca85508007044c1aa82710022001c51f8a3d0bb2003452084a117e2037c0008d811b2a1c1c63b8cb105c202646638c6305921bf43698a1b0c86290c52285c71016044c13b8005149239340f483570cfa0a7400b817b001209f40a7806b1cbe37946f6800b0b0a000c1168018802f373c3848e5f02260d5400f4009948a000452185c704e22904250800718ee32c41708099198e004451e8c6305921bf43698a1b147e17640068bf101be36043218d950e0e202c131801503aa09c452084a1000e31dc65882e10132331c0088a3d18c60b2437e86d3143628fc2ec800d17e2037c0008d810c8607a41ab867d1486171c6ca8707053a0e94345871f000a3934524827706aa397c00f80a308fa002403c81f7022a051c499875d0f722392004c015000e28fc63b8005002200341388a3d0bb229042508bf101be) (q (ReplayFast.packedGroup 3 0x144413b8001000a292410786350026034c1238cb1119e1a8c120800c801300242d481ce800700240018bf10b52073a001c015148209dc00080051492291410786350026091c4678051000e31dc0f4800b1afe12846638cb105c2140433683d10006028c35185a106160634004800f0396018c0d8854b0e6628fc07886d31436003411d89d50b6a16a42ce8c6517b6073c2ed871f12a202843f98739077e08bc16182370f05003600a80051c9a36540058d7f128206f442c8277148a00240e58a491cbe083c028854b0e0e023400689d90d4e374402e8231014e0b44427888a801f00540028a49000229145208e5f04ee) (ReplayFast.packedGroup 1 0x52080150d0a00042d48e0c800300540038c7703d2002c6bf800306a22904007800917e2054407885f313b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008804000004000000000000008000880004000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008804000004000000000000008000880004000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008804000004000000000000008000880004000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 86, 103, 107, 123, 182, 206, 215, 219, 230, 234] 0x44008804000004000000000000008000880004000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
