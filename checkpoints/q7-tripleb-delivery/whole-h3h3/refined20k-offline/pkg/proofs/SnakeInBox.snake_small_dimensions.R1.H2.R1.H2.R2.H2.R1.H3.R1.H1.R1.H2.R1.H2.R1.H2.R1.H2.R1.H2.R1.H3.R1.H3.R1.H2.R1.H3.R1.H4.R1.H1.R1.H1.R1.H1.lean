import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xde1ac33863)) (.fork (leaf 0x2022043f861) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11361f26a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe05b9370)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x146685508)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11f80e)) (leaf 0x117197)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13065927a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfb5ef3dc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1606b9296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb4d62234)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x1398c2)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12a824)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x152e9e28e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1246)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13b66f4dc)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x108e0a264)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x16f6d729e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 28 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 42 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 50 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec578ab)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x118e2a26c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe5dc4250)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14c69128a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x121892)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x101dfc260)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbdd742e6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128649276)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf3de0258)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdbdb024a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14167b4f4)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4)) (leaf 0x1722d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c5788f)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x115623444)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe35bf24e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14968b288)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x120810)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x133e604be)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfedf625e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1626bd578)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xb8d6a236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12b8a6)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x156ea6290)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13e675282)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10ae0e41a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x151872)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 37 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x138840)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe7dc838e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14f69728c)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0d9a244)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x140850)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1696cb594)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e80c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c651278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15deb4294)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12681c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x144681286)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x110e1a268)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1816fb2a8)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 42 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc4087f)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114621440)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12789e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x148689288)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc758723e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x132e5e27c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfcdf225c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1616bb574)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb6d66234)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xeddd4254)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148860)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1418d2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1508f0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3946a8c5)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11ae2e26e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe6dc638a)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14d693524)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xced96242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x137e6827e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x102dfe3fa)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1686c9590)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbfd782ee)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a64d276)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de4258)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x14a8e4)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdcdb224a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14267d4f8)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1348b8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x17def42a6)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 38 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14227c4e89b)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11762726c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe45c124e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14585a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcad8e240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x134e624c2)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xffdf83ee)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbbd702de)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x126645274)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd9dac248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ce12422)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1776e72a2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 3 3 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11ee36270)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe9dcc252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x150e9a28c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd259d338)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a66d4d8)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x106605262)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x16c6d129c)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc357f2fc)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13d84a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e82c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15eeb6294)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdf5b736c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x145683504)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x111e1c268)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e440879)) (.fork (leaf 0x2022043e879) (leaf 0x15787e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x113e2043e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe0dba372)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1448d8)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xc658523e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13165b27a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfbdf03de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x160eba572)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x121e3c272)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xecdd2254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x153ea028e)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13be704de)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10960b414)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1706d929e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 50 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba354668c5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1378be)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe65c5388)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14ce92522)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13766727e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1025fd3f8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14d8ea)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12964b276)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf4de2258)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x15b6af292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xdc5b124a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x141e7c4f6)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e615428)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x153876)) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 15 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 26 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3545a895)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1368bc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe3dc024e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc9d8c240)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1346614c0)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xff5f725e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x14c8e8)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xb9d6c236)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x125643484)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13f677282)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10c611266)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x176ee62a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 22 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 40 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb1d5c2b6)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11de34270)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1298a2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd1d9c244)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x139e6c280)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x105e04262)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14e8ec)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc2d7e23c)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d653278)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf8dea25a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15e6b5294)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xdedb624c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x144e82502)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11161b268)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x15587a)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3345688d)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x114e22442)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe2dbe24e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x148e8a288)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc7d8830e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13365f4bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12f8ae)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x161ebc576)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb7d68236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xeedd63aa)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x155ea4290)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13de74282)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10a60d418)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1736df2a0)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11be3026e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe75c738c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1468dc)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x122814)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13866927e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x168eca592)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc0d7a2f2)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13c8c8)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12d8aa)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15d6b3294)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdd5b324a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x142e7e4fa)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x154878)) (leaf 0xee19c2b847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 30 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 49 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da394568a5)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x117e2826c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x128820)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14be9028a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xcbd9031e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f8ce)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x130830)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbcd722e2)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13b846)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x159eac292)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12589a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140e7a284)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10d613424)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x152874)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11a804)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11fe38270)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xeadce252)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1478de)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x123816)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13ae6e4da)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x107607262)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14f86e)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc4581300)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f65727a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfadee25c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdfdb836e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x145e84506)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13583a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x15687c)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c440871)) (.fork (leaf 0x2022043f841) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xce12423843) (leaf 0x113e2026a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe0dba24c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144858)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x130e5a27a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfbdf025c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x160eba296)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12163b272)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12a8a4)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15369f28e)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13be70280)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10960b264)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x16fed829e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5a8b3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13783e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe65c5250)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x14ce9228a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcd593242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x136e664ca)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1025fd260)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11d80a)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x128e4a276)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf45e1258)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdbdb035e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x141e7c284)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e615266)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x17aeee2a4)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3544e895)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13683c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe35bf37c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14968b514)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x120890)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13466127c)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfedf63ea)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14c868)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb956b236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf05d9256)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13ee76282)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1338b6)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1518f2)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 43 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb155b2b4)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1388c0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x129822)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14f69752c)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd159b244)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1408d0)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x105603262)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14e86c)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e88c)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12ce52278)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x15deb4566)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12689c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x144e82286)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x110e1a432)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x181efc2a8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x114e2226a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xe25bd24e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x148689510)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc758730c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13365f27c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12f82e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x11b806)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee5d53a8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1488e0)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13d673282)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x172ede2a0)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 14 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 43 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c678cb)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b62f26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe75c7250)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14685c)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xcf597242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x137e684ce)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1035ff260)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x168eca29a)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc05792f0)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c848)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15ceb2294)) (leaf 0x3ec3f87c0f71cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdcdb2362)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x142e7e284)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10fe18268)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x17e6f52a6)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 30 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 38 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 49 3 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11762744c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe45c1380)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14b68f28a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcb58f240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13f84e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1005f93f0)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x126e46274)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf25dd256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1596ab292)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12581a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1428d4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d613266)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1776e75cc)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 14 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb355f2bc)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f637270)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xea5cd252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14785e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd2d9e33a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13ae6e280)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x106e06262)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x16ced229c)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13d8ca)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdfdb824c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x145e84286)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c436)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x185703604)) (leaf 0x1b235c2c857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023f44087d)) (.fork (leaf 0x2022043c871) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11462126a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12781e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x147e88288)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xc6d8623e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e8cc)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xfc5f13e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1616bb296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb6565234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xed5d3254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1546a128e)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x141852)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150870)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da394668c5)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a62d26e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe6dc6250)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x14d69328a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1376674cc)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x102dfe260)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129e4c276)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf55e3258)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14a864)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14267d284)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x134838)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1538f6)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 38 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f897)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x116e2626c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe3dc037e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x149e8c516)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xca58d240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x134e6227c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xff5f73ec)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1646c1580)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xba56d236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x125e44274)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf15db256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x149862)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f6774ec)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ce12266)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x176ee65ca)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 40 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb255d2b8)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe95cb252)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x15069928c)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd1d9c336)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a66d280)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x105e04406)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x16bed029c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc357f23c)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x12de54278)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb25a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdf5b724c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x145683286)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11161b434)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x184f022aa)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11562326a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe2dbe37a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x148e8a512)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc8589310)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x133e6027c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfe5f525e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8569236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12b826)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13de744e6)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10ae0e264)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x173ee02a0)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 43 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63cc6d8d3)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11c63126e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe7dc8250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14ee9628c)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x122894)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1386694d0)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x103e003fe)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1696cb29a)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc157b2f4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12be50278)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf75e725a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15d6b3564)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdd5b3364)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1438d6)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110619430)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1548f8)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 30 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 38 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc568ab)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11862926c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1288a0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14be9051e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x121812)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13666527e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1308b0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbd5732e4)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b8c6)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12c8a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x159eac556)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14167b284)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10de14266)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1528f4)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x139842)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xeb5cf252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15269d28e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x123896)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13b66f280)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1328b4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14f8ee)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc4d82302)) (leaf 0x114197)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12fe5827a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfb5ef25c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14b8e6)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xe05b924c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x146685286)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1358ba)) (leaf 0x19e31c61847)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x1568fc)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x94213acb03160a08743678792821f0e440874271877e09be130879684d70ebc3cd41e78f22065404d803903cd013615d804d058109a62ac878a84bf00fc12f40cb819615243c742658cfe1e52130c75707861e6a0bec7a5039a05f40ba425d899a1e1a023c11702e1011602380450f19029e1a5834d0135029605280a7012d096e18f831d012d09663c985f70dca19ec3a98254846f189411b879084af1e4c34e88290d3d095634c879284a71c5c3cb425182fe05da127c17102ea00d40c0c1810135093636586d10165092e3ca881b0dc1092637886f70f4d011e02384490f2109161f183b284872f941f78be683ef2f745ef81f70eb61e4a114c3910451090636086bf016508ee4d189b4845b279c0c289e88453084413440d981b21e22113c78f0a7e1712112c6a10f2507a618381e884471e5424f868f0dc106ae0d5878e8443145c28840c1978e03045e4421f8c361b8210ecb0305962c1210dc28f075903563c487c301a9086656a8aea842f2d2405f8b4a840b2fa4102421586220ea2106c7f70761030e0618bf2840b030c5f8420186020802049c78b0ab2024c2ab420387820eba100c79b07c207a20fccb93069e2e520fbcbdd07a22f7a061cbed01862fba0fac6570cb21e9a0f6c78b0aae207c2aa41e983d21e6a0f5c5f70ea61c5a0d6c1ad0f1d06fe0df879283d30ef41d841a983521e3a0f3c79103ce1fac13041e784ca1e42085c10b0a421e5a0f2c22d0452025a0f1c78d02320e4c07e41b3846206ca0f0c1190675076616482c70135074e3cd882f0e99072e32d8655016507262658786838f0c440e0c3e1075106e635b81b8837f025434e81b98d7602ca0d9c22f012d037e06e80df0135068e3f085ac83431d943ac83b0833b0f8c1d4419b8752066614d8299012d065e0bc87db02e902563c98699012a1a720cac26b04e2026a0c9cc0d183904260848a4a83230424524418f8212291a0c5c109148905be0848a42819303244b4416d8192259a0b5c0c912c905a6064896282cf03244b040db81b6256a0b2c0db12b1058e06d895682c3036c4aa415781b6254a078c0f1127d0556078893c82a703c449d414581e224e20a0c0f1126d04fe005892e827b03fc46b413b81fe235209cc0ff11a504c607f88d0824f01b445a40f981f22292092c0f9114503ee07d8896820303ec44a40ef910e040407788788247040443a41218dd61e5208fc2010bf21e5a08ec75908e216b208dc78901120bc4068410f84560dd2086c57b0a361572084ca3f0002290207ec13f0f1900a63c480d10052035a07bc78b0aba202c2ad40f5915a22bc03bc47300ee1e4a078c933017224d206dc94f12a2033e08d8798819b25ac4b680cb82621e2c2a1878c8193257405e895e815f129c057878e80df247c48e88f10fa623ca005c00b12322422005c10900de03fc46c80f3119603f445d80f91156033406580cf01b603c4064800b1836306441d400b80162122064c0c910ad03c607a886081b703c443740cf81b621fa065c0cb111d033607b889c80df03fc079806d01f203ec47688ef11b6237446b88c7119222f445b88a5112e033c07780cd10ee21e4439886700de2192067c8871102033c3c4410981fe03cc0368903120a23c4479810511d2235c46488b5115a1f04457410591e623c446d87cd11b904060808863016a2192080c0cd10cd03fe46680bb119d03ce03680fd117101b607f810101e603bc06688891116220c43b887910e6219c0368864820303ec44c40ff81f2229a07ec0fd01f603dc44d40fd81f222a207dc8910006224a07cc89f016e228207bc0cb01e62232065c0db019621f206dc0f101b621b2078c0f501e2217a07ac0f501ee306460b883881ef002c42340f581922152079c0cb01de21ea065c0db019621aa06dc0f101b62172078c0f101e6305c60a883681e7002c42240f18192214a077c0cb019a21a2065c0db0196216a06dc0db01de3054609883481df002c42140db81922142066c0cb10b2033406d8c11181e20c206dc00b107d0336064884c8197032c0668c13182220ca066c00b1081032e42780c98f06212a005c77f1079002600488090015031600488070015030e0048805001503060048803001502fe00487fd0015001e00487e30015001600287b7000d02f600287b5000d02ee00287b3000d000e00287b1000d000600087af000502e600087ad000502de00087ab000502d600087a9000502ce3c287810f45026e3c1877f0f4102663c087850f3d025e3bf87830f3902563078006812714cc00340918922001a047c48d000d0236245800680f7122400340798906001a038c423000501be210800280db107c0014069800e106c0024065800e10640024061800e1054002405f800e104c002405d8006103c000405b8006103400040598006102c000405780061024000405587ee0022029c3f5001101461f88008809f086c002404d84320012025c1e50011012609280048083048c002403b8242001201ac11f000900be07f8000805b023c002402b809a0012014c04b0009009e0168000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcd6060833486630cc419a436997222e8a1b3cb8f17450d965c88ba086c32e3c5d0435b96ca2dea1abcb6516f10d56593818e86a32c0458b434f95fe2c5a1a6cb0116290d2e57f8b1486932b54576434795ae2baa1a2caad15850d0e5578ac286832abc562433f82d22a5a084ca0f02110cf650881088677278c4fc416d93ca27ea0b2c9bd139d002e00589ae82ab24340a040ef82aa03bc471415591be23e209ecbf5027904065fa8bf881f303e44cc400b81f2002c4cd40fb8202260a07cc33b02aa05b40b280fb01f2252a19dc101130d0ce60808984827b2fdc09e40c397d6030a0fbcbdb03ed0cd65ec81f6855b2f5c156433397aa0ab2060cbb101810cc65d780c0850f2eb4143427197560a1a0c8cba70321063e59c818e83172cdc0c54217966a085c1388b42842f085c5a8432f95e20cb656e832b95960ca655a82a7953e0a5e0028a8882d3296c0b4416394b2058a0b0ca5702c1084e5298144800b001c14b800514a2084c5304005800a29ba14bc29714f9042651081088263287c0984125943a04920b7ca190245001e193816f000e285c1538a26800f001c51a432794020c964f5832393aa0c864e0831f93660c5e4d08167931e055e066897c8283248c07a40cd852a03340b38157128a24840a040cd819a25ba14ac90b04c3237c47a404590e601120c9c871008904f60c9813d052a300a09ec13d1815064e0c98261052a3002130c13d181103060608bc504c22eea060c0c1179d0a1e1438bc304c22ee2143c0c1179906460c88bc104c22eda0c8c0c11795063e0c78271168d063e10b8b548317062c1388b448317085c5a9416b82d609c45a0416b842e2d3a0b4c16902d6084c534416b800a29da0b4c2971509058e0b181690426299a0b4c00514e9058e14b8a8282c305840b1821314c9058e0028a7282c30a5c5404145828a05841098a6282c300145384145852e29fa084c109028a0a9c5174145800e28f2098c19102620a9c5164131800e28ea092c18f024a0a9c5154125800e28e2091c18b02460a9c5144123800e28da080c10102d603ec4a48162820303344b940f581ea05a40b08145128d03d60668970808b04c414380f5024a04040918044806f10d401b8786861f0c5c3cc41df977a077c5df42e38e0e14642cf82c682432cb4595812116560b8c596412182421e4a17bc2f70f11066e3cd83df03350c363cd83e30335098e5818b0504ea098a033c0b708c6117a031c0b700ce018a0eac79907be075213cc78b0afe09e214ec0b7013a020c031422181720882086c10d0f150a463cd829d0339071e0e3879a80d702ac05b8085052201aa06ac0d501b10c2e1d8879a86070ea43cd42fd86761e6217dc55f0f150be600085e8818b03141fc42f3898e1e1a177c4c90f0d0bb634d879283df00040f742e98d3a1e4a172c64b0f210b861968796820702e408142a185421e4a151c2a30f2502fe05f82fc85bf02f429d42dd816e018a16dc0b500610b66370879485af0cc43cb42d5865e1e5a165c3450f310b261a18798858f02e428842c38aaa1e2a160c55d0f150afe2ab878a84cf099c3c840d381a61e22068c0d10f110ae61d5879a835f06bc3c741b183621e3a15ac0b708bd054e2e2878e801300241fd413986a20d5c3d240fb82a604e4493891f123a0ad409c892700de24a43c48909121a23dc07d88db015e237215ac78701ca1e2209cc139121109060e881b4846b2c0c1208b04846708cc11a8096856726742c1899e83d707ac3cb42b18616025a06bc0d70f1101160228884827304e448841f783ee2f8a156c1f717c103d607a88b0850f0a1c46042ab8112076c0b84273956209cc55942a996061af458242a7944a03c451142a593ee274c4ed429f9562197455942638d8e1e9a0efc3950f3107561088344838304641a14143862a04fe1c981268277050c3c6412786e61fbc1b6410b8d721ad43d341058ce619dc0e0879a81ff0224079c3e902e103c6078878903be177c3c640f183aa1e3a06dc3a90f35032616c86bd0f25031e1318790816302d4212406d82161e2a005c29f054a032406d80f9129a03c409d8127001601b407980ff125e24c408280c711ba236c48f891d115a22bc05884b90f0d031e45a88c9027e236c48e88bd018e1e2209fc8d7118a235447588ff12122452093c12711ca04fc03788fa827704fc037813b11fe245c0058930854b03344bb429f92f226220aac0cd12e903e60aa829f0272245c07c813b12010a7e49681391222242209cc0f911fa23ec08280fb81de238207cc0ef024e239a077c139053e0a9407c80fb008a03ba152c0f511650a7e14388c2808b1e2444080451105001e518800714650016535800514d90a5e3ca8a79046e29ea138c789167a0bdc59d42618f1609843cb8bb30e6a2ed2130cbb307022ed20fbc1f717be09845ee41f78f2e07dc5ef827117b907de0fb879a852b2ff40628bfe827b30140048c068277049c475813d050e03cc463412782760a5407a8126852b0a1c46240f5915a03d43c38075115d03363c5896b019a1e3c2a4896c8427297c3cc821314b90a1e45e808b117d0a0e48e891f0a0a140c059427f95562afc5608ab115662a943f98a9a80d701ac031427d8852131a13dc0b30176026a13cc42d0abd09de1458281013502061f48251049e020404d42518226) (ReplayFast.packedGroup 6 0x8c401941c18f320f840e041f3845e0c4c0f9443f8cc209dc335835084f70ce413d443d86260c5404b41ad86221e62054c79505b2092c0d684a901521e1a21dc1b308730dfc1b744379646062a0dec1bd036e1e920cbc1d1032d0b1e29182c6815f02ac05680968147028c057878686ab0d541ab4289950e2a3a142c28505121e9220bcb0d042f105c590821684bb1c945ca424f803a005c0e8824e83931e1c0e4880b04b90f462bf83d081cf247c48e80e70f110a2655882891565024e04981ca850b2acc1428ab0886b2ac43f98ab286470c8c0b5442f8cfe0a3c3c942b98f360ae43fc830a883f1e34097841e81cb039428187868283050425488dd00de24220a0c78711e6028c46e814087ef276c4f843a38f1610cc1fb430f882a0e8a13fc27f061d0f6e3ac83da83030f6c3c9413982fe0602070c6830d0e026206fc0e101c604e406f40b18882150421480b0884f1e1c376843305dd10961f48046880b279c20289e88847027404f8096884310545ba441f873203f2151c7e50545107623680b281a71e641c982fc81a30d743cc407981a21f24069407788ce17c404c40678f2601e4033407580ea01da20dc3e50006026a1fcc003059e026a1d0c1770f8605ca170c10705c10136078804c84a71e5c04c836b04a50136044817080530e84014804d0135028e051878887b32a6c3c88abb157a0a7c54382a687431e2406e807f01ad06760ce879a86d30bc404482ba851b038407187a483e70a3410781f2828301bc0a083dd120d0d4605e80b285db1e4c1ec82ec83bf1dec3c7412183be2e341b483f9074101b60ef812100da2b045698abb06a10e960ef83a48833077c1d0435582420d520b5c06d024205aa0c8c1df0321085e09082168673011419c416f875a05ba0b0c3ad02c1058e1d68162867f0eb419f40fb808a03ea07cc04501f1051601b83ad008a05145794007808a0eb401b8006800b00dc02283ad0009055e022803702ad059e022803702cd079601b83ad008a0792091c037008a0eb40918acc82fb011401b817c8283011401b814080df011401b806e82cb002c0b2433183be0cc2060c1df01810cd60ef8334850f077c143427183be09c21adc06d06b50d5e0368356831704840c5418f82422ca40c7441780da2d8220ac06d16c5104e24e84a10131104608b8102881f083c15d412d825204b404b440d823205da205c0cb0f15102609a8137012d101e11689f488071e2c13c842d0afe100a202c5b70b6a02ca17dc78b05f6100e40e826882ab2ac40aa8ab288030e64099836c87b71ba41ed43ff81e2065a1fec36b013217c439043fb8f1e04bc0e781b087f32e7c5bf8b8687ef174415f43f597260f945ca40b58f1e074405081ae806300dc0228031047602d4159898c87e71e340e783f1823204ea187c79104e62afa0c9c35f0f31002e022897907e2002a036cb57061e2d62022c94100da250a01bc78b008a00dc0c943f181f603e21f6c79904220fae1c882fc87cb1cbc39680b287bb247c072891c84a717bc12943db88e209521ecc81304490e063c7812f03ae06a2164c78b0e66147c0f6420987021e5a024c2fd05920824024809a86a32b445748afb06a10f4e3c5857b0a36043440682fa87571e3c0e783aa87a315ec05943cf973a2e7c0fc8b7d170d05265c38b9881eb26740a4899e81df0acc4c6826080df03bc03780f4879b2a3c55243cb8ba204721e4cb930e5e2e52169cb0305a62c121e3c3e904220aec3fd82c4878b2dc45c343c3820204f2126c3bd076501ee581824d160901e603d807905d10efe1108098877708940478254874b1e645bf81f906c22e2c5ce83a0858f144c163435186a20cb41aa8b2306ae062c1d243b7858e02621d8c0cb0f150ebe57d8b10875b293408f8a4e875704bc0d443a987220dd21d3c1d103510e961b08b6307420e8e5ba8b8b17390326064809a87430cc413880c306660404102813c873f14f42a08098873b271c4ed439b88ca0ad21cac79b07820ae21c6c7930bee1d8c12a426f87a609ba155c3e902320aaa0ffc5c7044d047e08f81ff0f250e2e0b987d902e90e1e3cd83e301b50de60e781b486ef151c2a2809886571e4c234876306131e4c2fb832a80ef01dc3c342b186120ac20f9c1f303dd0dce10781ee8407080c3cd431b822a040a16dc31b0632025a019c03302660b6a1b5c7050e0e0262197c7050bfa0be2196cb111626087457b8ad915c50cae3c986e504a90ca61bf82ff021d0c9e3cc83e9022e0bf2192cb6d170505ae5ae8b3102d50c8e5848b1c86432b7c57c431f95be2bca18bcab7159900160028aa0854f2a2c550421395162a9a0b7c16f04250a5e4f68a02852b27b4504415782ae275a145c9c313ad0a064e189dc816b02d44da427b92fe265a130c97f132107de0f2832f161507960a2832d15e905160a2832b15c105160918329159d048e00382a71571001e0028297154500160028123028a001c52a4005800a2a32091c17d02460c9c50d417d82fa0c94502417d82ce0c8c4f7416782ae0c844ec415782ae0c7c4e24157816a0c5c4db40cd87720ed40be40b58062059c4d240318062055c4c94031828203344c0400d801e003405a803f03ca00c20aac28b0cc219ac140827a81df03bc0aa40f581de243407a829512490506077814104c2243a060c0c103ed))) (q (ReplayFast.packedGroup 6 0x6445cc8b9b03f20c965b3832488930c8422444898de6092a140c9bf138e0a04244441b95fa2c420b3c9bf02ce08b40c443b980ca017c20d43ad86a22e621a4cb9307722e5219ec99d075a267a0b1c33d02c504260848162867f0cf419f410182120cfa061c0c30201048e091834888e7048c574445f82462b9a07cc0f908e504c6506813087cb26a41f242e785ce1e4a10dc21b0f35034e0698798858f117c3cd4063813a018a14bc53d058d05be14b816e8147282c503813101450b7603a82dc891b05c40168176852b27c414a447593a6115a172c49f0946026211dc23b05010a5e0ab822d052d05ae138819102d503b655e847481d3247c074891c810b0bc404240eb81d603b20fac1f505c910d621a816e80f301e43c4445982d22e2a21ac30f052d09965588ab308b209921ecc475086a0f62245caa507b5122611689f085a32c0c58282cd859a0b443d2404596222b8c21b8af7031e105c0224487941604c2242c709172903465c980d11729103e1ef80970332103a241c9a707c9021614d808484370f0410d43db957611d2092c2610475028e2218125014508de11b8794810b021415d406d95520d0410c8a8715de2a3c0518aa516062c1403686d115622aa41a08219150e2bbc54780a3154a0b4c1ed806c890308ec4e443178e221c3c12a430f84760a2a156cb03160a0b4c1874205855a0812179c2f3062d11fe1538419062d11f65488aa4861f1b44187447b95ee0fae55d847515c50b9e3a983ea8387281c092417d847627244ed4035811200d2076c0ed0f4902ee0be816e807b2e4c05d8b94806700f404f803280f3022403c40c583860b9c0624479814206ec12042e18f2e0ef417044778ec21d7c3d343b5876a0c2a0f2c2a7062d06364f3818d13d100de01b81e515de0aa4191441580fa026a033c067082910b619b80fe882b025405942d585aa1e5a134c78b0afe10b41344257884a02ba0dcc1b908da095a0b5c0c1055a05aa167c2d301362c0c1678b0487f32c0c58282d307f201ea1f5c5f704a90f0e1ab841a875b16242c780b2874b17c422e4005800a0c5a199c6a9080d09fe2f8818084cb198405942438f2a19c437982d883ef0c8c01b821d15b105ae061820507850486199820481470994121827e808b090c0b48121074a0faa01bc265014626c420a816b075a00dc02281f7163901b6132824300d900c64d880a300610c5e1328316869309941a4421984ca08620a2c265014626c420a8144800b028c4d8800482af028c4d8815682cf028c4d8816683cb09944d880a3082a07920bec0a3136205f2037c0a300dd08ee4d8823a82cb26c40b2400b9362002c4de89d08187090c06142058486081223ac26515a111ce4d889ba87cb26c44dc412384ca2b4a003c9b104ca028c003831708d6048a05dc0d101760f920ffc45d03fd034e1f480d288df02843c44295852a0492112c5f7044911ae54d843515390a964f082a4880f1e4c33886e905d10b5e4e989df080d0b5616b87d705a90d465c38b0d06a111a62108b8a88c71884311809885f31e3c0e880af035d0bce1538189852e05ba038c2d900e20bca058c4a30c4602c20bcc9e7031227a2070c09901c20be209cc13902f10de61bc80a391b62374051878888af27244ed845688ab022422a446188862aa222fc3e3051e080a22ec5990b36026222dc30705dd0de60378908844b1e4c372822485db04bc1bc40778f260bb403b825683fb047c0fe8346861f0b3c365830e86d308441f4836884ef2ac413b8ab2857b022415e443f824a27c4503441995620f6e21f8ab28083010404d4351842e2dc215ec2bb0fea0af21a3c3db0f25049620a812482df10540b74131882a04c219ec4150679042620a8108800f10540034005882a0012091c41502450c3e1a8809a85fb1e3c0e781a880771e6410881d500760bf2149c2930cfe1e4a13fca8f155609fc1a08ad3068e2b9c1a58afb06aa2c441b08437061e106213fcaab04fd018e14d808500c50fee1548aee81a303440c9809a87571e3c1fd87cb07551166558866b1565115e11689f087d72d9c5b843b983260faa062c3b90189092e3ca86e50c36092a20ec7950dca087a20dc41d0f250fae068841a806b07440ba803502e10b2e3cc83eb072200ec165441d883a06fa1abc7930d6e0d5a22ac1d102e10fae1f58798849f01f412740d38f320464069421f8f2a1bcc10f4267819e0eda0bfc17f02260e82063c79104ce1ef406344538116065a228c59f0b420262227c78d039e04bc0f14415942a071450940f9882a03e4226899481f303e44d5444d933a267c4c687df131509965648ac7052609943c943b786d60eda225c315082107863cc83e103c10ea618883a883d307a43cd42b588ce0ad21d3c3a70f1d112610b8b0d161e0aa4577831e814b1e3c0dd80a50355111e3c5857b0a3a0b021adc2930f2619ec3ca43578bea0bb20d8c78f03561f3c0d842ef8f360ef415c416d82da274c4ef408d85de023417941b5837606d20c7c18f06b505860c78356824b04940b0441581f226b21adc41506b505a620a8b7682c7058c1d68169153111160b18a948887058c549418b964a062a131c21d0f2601ec2c6858b04c511060518788838b1e2c0e285d50f0d0ff60518788865f1d4c1fe404980921e620ffc1ff0f1d08c6344832e8067) (q (ReplayFast.packedGroup 6 0x6f616d837281ab00fc06a41b7894a1e520d6c67b052100b63c681cf025e00b20bbc1770f35054e40d8152834f122c1ec83da834b10bc1ad879a833f0f0418883b281db0f6c076846b054d06760d683ec805b1e343cc83930059039648f891d01ce039420c417996061b1c58240438f1a010c20f4177862208320adc1fb0135011e1f080468013077400441418f1a262c159808c82770b5c243412d830a05da087c12d05f90326104810e802b0054008879b0632066a05ec0bd0191013e3c5842905f500b63c6879903820784027802c81fb0ef4180830a81d70d041a1846b1551036602282de817f0bc4044820b0575028e1bc8260811b2654241406d8f0e1ba424f81c880a71a143ca40458e461ca43d340278f321e6c18880fd0f361e64188878f004e04d409b819a804f014c54389ff0f360ee4005879906221e3c013878b056604ec1c9898b12f203ec4ca8483139a05b4080843916ce1e5c1c88a9b0f222e945e987951632050409289c9054a121c221806d038601140ce8299056e1e243e7825680db274c22b404595de2aa41a08a8715b21e4c5bf8a8f00da2e4c5ca83c903260fe402240538f361e64188802706de04ec3c987950dca1e641c887910c3611041c783890f360c443c7817905720a4c137805305b2036417b878903620bbc18181b7037a0714123823f0f2e1e2c1128427059a03ac05f40558f2a1104338841c804f1e6c3c787990f2a04ec11b83910f221e4c188802700aa1e3c3ca844106c608dc3c986e5047203643c5878708661e240d882e1038a1ccc24e81ed011a067a02aca8700aa1ba43c380a10f11009e013879b0622066a02ac7990f2a05042208b1907221e4456c879304862bbc3c4879b0f1e1e6418882b9036201541dc800b07260e844e6816d071e0e245d28b7f17a627fc177815f02b606dc5b38103024a0b4416b833705022e4c051419f8a3a072a09dc79b0f320c4409340b98f260a3c1e0820e804310f401081e280831e6402080b906221e6a05cc77b0f2902a61f1845480cf05e43cd404180821e340d381a5033e0ddc3c8831b0f360ae4137879908de05e43ca8787051e0a6414987930dd202a417587890f261e541a9879707fa0284057878701720e2c374813b08c616fc233806686ef069c09383910f3103f61ca879a8083069c09383930f3100b608c80fd081a12ac0168040843f1e54376821e857f0afc3c542c38f1610cc161420d8f360f84106413b82761e2a1acc313015d0d4e1a98795060e1dec3cd43538f2a1dec17742c98e66147c1d142bf88660afa083c10708210a363c585c70591037e06f835306b20a32162c0890f1108d61d8836c831b147c1bb4111831a04420eac79907220c440ea41d9851e0764162411b81e2046a10ac01d003e1e441158195040e0e44063417987be0852079c1cf01e50446202800302f2026a070c0990bfa0382028c23500060322025c04b00a201543d240418082044404d40f581ea055224ec6ef08661ccc24e43778f160ddc15f4315862a0db21f8c78d07260fc2193c79904220c9a23cc01d002e0202018c0310f150ee607c897901f506e60dc8792876b1dec3ca4303876a1e6a034c069077108961128792841b1e6c10683028193032458140ef81de1e2a07ac01f003603d21cdc68f073511b61bf83748277172c1c240bd817a08d2020c13b01fa0102175c23705d50f5e0e285cb035d032658282d3019103f609d802b01f90e86257878a87171e2c2e5853f08050e163c5853f088d0c6e3bd879485770054008819907c60aea104c73504110bae1c2836e825304a4083831a824b262c3c6878b12f20acc092411387120e3c14640e38f12038c17580d68053044c0144347961e085a151c0890715079e0bf81e681bb1e4c33d834680ff1e2406e807e8543175c2ee810a84cf099c1d0420f8f260a8c15040d38f32083c18980d287a71e2c29f83d2840b08143ca432b8dde11b20a3c7930cfa0caa07ac99d133e1e2c159878d01ea051a0aec15d036102d63c781bb0169059e47987870f1224241ee8166864b102423c414982920c945cd40f3823203ca102c6710409072623381c883070f5c0c1817487331e543bd879b07320c443cc42c18b8e147c16043998f2a1dec3cd8387053208ac1cc41b9879206e41fa41eb8f2e1ccc28b870703d5051e0a3809a88f7085c23d8b0c81470cfc05141498f322dfc0fc8148895304cc25443b586220ed2257c97901dd00ee3cc83df007512b65d2827084bb09745c943ed8f320f7c1f644ab87c204640b8440d87c210321ccc38705360e621fbc9c707ee070a062c383018903be13d848301de0f920dac0a1036910063c482f100f10e661cc840106da12a60958096836b04bc0eb81b4826327c409844a186f212820fbcabf024505160a281f6894f0a7c54344a184f6120a24ec5f70c6d126e02f807a89171e4454e827309150366050878880ff01fc06c449987c606641d944978262058a0c5cb0d03150e561478394892b1114554429d83320a74207446d88da1aec351413d851e0912061c0c30279124e05782408923119c12a448f8b0a161c3d3448980de09821eacabf08bd01160aa804483232dcc5c38b9f04e203040618191027901165548abf02460d2c02243b587aa0ed2022caa508be0f6c57d8044840b12243ca4191840a) (ReplayFast.packedGroup 6 0x1e640a58ad911e206f44df80f902820b5c4ff8487138e1e343c582b3131625e405181d701ca1e545b4813b068208643c7817b15361e244848ba513a60bac11681d115222a940d38ae307d202242128035048a039c0028321060a2c6421b815b05522bbc180831f02c2088a122c797077a02241f482ff048a126414c82d90125056e21b8b69069a105c0b082b681cf1e5c1bf80e701d2056c053432b81d20ab2111c347056d052e3cc878903e61e3c035840907d20224049c78f03a2052a02ac7530f2a1ba437986730c3610cc39985f700aa03d4111849d06560f5c1cf809282f705ec163879282f705ec3bd8794827b0f04188813c85872dcc198819080a3105c028845916ce0bf419c405196e20cc419a8051066d05ee3c487930f3202243c781d100d607cc2128409015e06a20a5c1b1035202bc2258117029605ea15fc78d0f160acc4bc898b11e21e1c00282bf05062a1c28e857b0e660b0a0c8c1910f31001654d8791000a001a19acb7f06cd06465bf819085fb07e43cc42b796d21e5c5b88331079e09c4090834301850a7e20b834705a611fc18f4141837a0502144c437031e05a422c82fd173a0cd406141ff83fe0b5a0fbc49503ed0a1e1a6841706aa2dc41b38b87173e0d3a0c8c367032102f61438288807b00f405e83ac85130adc1a541f783ee0ad414f828880a32dfc3cc8b9d173e2e4c5ca83c9170e0d7c028433b869a106c19d4345974a0d121a7c2fb06890d2e15180c280bf2bdc02f83ea868b0d14061433986ce0ce219bc2fd066d0d1613882a2868703041b3832d03f22df218ccb7106310d0654d8791068a129c106433f86960ebc19dc355086e0d84234833985fa2e7419bc0c3066b09c4090416982d20d92198c16917190cb62108364863310845c6430595fa2c4a180cafb069d078e57d8b1282db078c0b642fd97a20cc2090cbd102410bee5e98330856f2f4c19a42a397a6048213ac49f0735063615b879280af015c0c640138532004a02cc0590f0d054e0a9878e84af19f412b400987ce0022083c305020d064e10c834c82230d743968193022104ce3ca81330ef61e6a099c799027e1e6418887950ef604ac099830c84cb24243c48265057d02ee1ed80bb034d078613a877b0f29002e00581e084eb1e643cd827505320a6c12e42758f360c441c3425d895204fa124c25d04e6092211bcaef065a2bec11b82a30471098e13a817904c50bde48f850512390bce48f891d01d214141564263891e098a05dc789121202ea072ca9b0f22125417940bb81ca02ea17aca91154a069a002c4a7000909964f4818513cd007e00f801d04ed017e02f806104c9006600b801904ed0bce1ea84a705bd0bbe0768ae284f7274c13d411182aa044216fca8f048509ee24082de8477120411d4213842603b2121c20f048504fe188813e846305440bd40f58c3208c2018c03103122a1c0f280f5000d029e3cb80a7042d016602c805b04f5044608882f285b304dc3cb82d9060e1e3c1de877b05710bae4e9822d086901460288b7085cf08b41fb42e1856612044fe89d305bf276c16dc22d087d0b6609b878f0ef61e6a125c2f704950b561548aef15ed0b460788174830f1e441c8818684172a3c10542cd8f0e1e241ee88f3121227f43c582b312f2274c0b742c18f16171c1e942bf81460c3c0c48a9b0f220794072800684a71ccc12942bd9522084a041c083081108c62f782308273105409c42bb81961e2a15bc6ef05cd09ce5c9872b1729099613282730f210ad60fb82a3024505060e5814112f50a9e10883e905e20af2152c2b309120c3a123c98b048d090e1ea8243054711ac55242938f261a0424842918f320a2e17f8391045611b2140c1c1034a019a015c78d025e0fcc015844e84fb1e2c39982be842f1e5c17f82d48397072c24183e5089a028a0ebc23b045a10fa028c21700a22c32021c78d03ae010a042c3df042202120cfc28f033d06363c58733031909ee20985cb04f9097e3cd83df0435061e10882f1030d07ee160878a839b07ec16b41878f2208cc12f809680fb07340c3807d02e9067e1f0819e84c3028c187400985ea00220c6c42b0319095e24f82b48263274c11689db026101be037848307ca1134244424783ba26541f2814112f612220b2c78b12f20acc250413b82ca04ea0f6c1e303f605b416b81ec84872b0422f4239958211ca091cac1024508de55f847281d71114075420f888a2aaa106c44301d5082e2218aaa838727cc0e142098772272a0ffc3b91399002e1dc800a81f303e44e541fb81f227320f1c0f9001500c6018828a83970de413d41bd86f20ce2037c06f04f5004e00981bc821f043c3c740e188c603820e4c1ff0f1d06d6044819681fb03f43cd412588b61e6a084c3ef054503be1dc80ef024a27f408440ef92f203bc0f14125836a24244bc80fb01f21e2c0a081c900de04940e58475092d078e037890882130724084418d8f16171c0c6413b82da04ea084c10903c6121a0f6c487021104ee09d810883c7273416b41e193a608b419d41dd80de0ce20dac1b50f11072e4e689c9054904060ee89fd02020ee40e541dd92f203ec07c81dd12f203ec07c89d3039608b419f89f513be27343c581b502810776483806f01de07244e682d7067d072e4e9800b045a0cea0e4c00b139a05b20e0c67b0f29)))) (q (q (ReplayFast.packedGroup 6 0x1e640f9808700630fa43c7806b006102de0ba814f035d02ce0798004810f1dec3ca402180421e6c3bd879480a31e3c097814300a101263c88a9b03ed00ae1c9812f05fe049a010c78f0f1a1e641c9812f07d204640e7802b01a60fc40b8848d0092021c010810e81571e6c3aa836b03a5029e169841681330e5c00440958f1e041c0d4835906d9024e3c9810b08ee0ba2048c27501310206164878a80ef0bf45b3406d843a106a020c04105d901763c780af074d015601b81250f2d01463c780af070100de01b877b0f2900de3c480370f1e04bc3cb8381015602b41588129087501163cb837f014d00f657b801907d500de3cb800506521e6201ac53f057606a200fc2010f3500764c5801f0f19006e0e8801b003a093c3ed81388063102401b4005800a00c43cd8799062200d201bc089012500d63cd83e30f1e0ae41c3829905361e24204808903a206c40a68174806305ec01a82a9006200143cd8a9b0f2226fc4788141138e06f407c82d702da262c3c6878713a604c411689db02c60d043cc83e102ee0c440f48ad9020a2d9c10c878b12f20e2c15980a3061e0a54072834d174a1e5458c82050dd20d5454381b9151e2a9405d8ae3083610dc19682fb068a2e745bf8468806b1e645bf80050f360c441ef80db051e2b6414d82990f0e2c64018817b153626fc0a089c7037a03e416b816d13161e344e98131045a049416289db02c60d041858b67043200dc08b878b12f20e2c0b982b301460544187844b052a102424a80e513fa0bac01a4037800a1e6c18883df01b60a3c56c81bd137e03e40a082d702da271c0988163068208643c3812516ce0c2c4e989db045a0a6c14c8b19006205ec54d898b0f1a1e2c4bc838b0566028c1878295092a039401a82eb13fa10243c481b5029a124a01acaef06020d545d28a9105ea08dc571843715ee11a419a828705f601ec1a283c9173900c63cb8125000b0c6c002401f8f1625e4159826080270bd457140058f12052c56c81bd137e03e40a082d713fe121c4e389d313b608b421f80e502f6004c1548a9b0f0e1e44002878b0f1a1e5433d87530dd201a41ab833d131625e405182eb05ea2b8c20d813b068208641a6878f174a1ddc3b98b1903a20154543803102962b6454d89bf0282271c4e989db13fe08b421f898b12f2028c17582f515c60c840f2801f003202043cc4031806a1d2c3a4879907c2093c20c834905522b640de80f902820b5c24389c713b610fc0728a9b0f0e1e4417a8ae3083604ec1a08219069a10dc0c7878d0cf61d4c374806906ae0cf4484803108ce0ccc12b40318552105c0b4878d0f0e02c44c588f116fe11640c88b9d006e05ac48f891d05ee03a414185070a1200f428e8297008a2d9c018832e806b2c6421b818f05522e945bf805080631c4407040138f121e443ca817b0f1a1e3c0a580050f1600d401880ab015a02240e8878701621ba43a980a90e961d24067805d0526047c3cc8425015e06cc009405d811207443cc8425015e00041cf83be80632a6c0de89bf01f2050416b89ff090e271c4e989db045a10fc24a898b12f2028c3c6878b05660bac54887870f2205ec00282f5046e052c56c80e502760d0410c8aef06022c6421b818f15c62bdc3ca80b1174a00c448487870f222bbc374867b0ea62b6454d88f100ba119c0368077031a02445438265063e0d1c161832305a6106417981448063242401a80890f1e074454d81bd137e03e40a082d713fe121c4e389d313b608b421f8495131625e4051878d0f160acc1758a910f0e1e440bd800505ea08dc0a58ad901ca04ec1a0821915de0c0458c8437031e2b8c57b879501622e943bb87730cf61d4c3cc83e9036a094421280ff030a02bc0678001073e02640d385170b9e025420b82c306460c7c05989790f1623c43c38b93172a07e41e4872d03d60a0c01840b396fe0a2204ac17904c603641fc40358f1e074454d87870f2205ec002878b137e05044e389d313b627fc116843f131625e4051878d05660bac17a8a910f2a02c45d286e916321d4c0a58ad907ae242404a874906d62dfc1498485006902563c3878d000a1e3c0e881a908161e2c1eb8403026a04dc54d81bd137e03e40a082d713fe121c4e389d313b608b421f8495131625e405182b305d62a443c8817b05ea08dc0a58ad901ca04ec1a0821915de0c0458c8437031e2b8c57b879501622e94374867b0ea624240ad805d016e119c036829300ee10240d980950122047c15f83f501660c7c2238347062e05a45b38b7106622e74138816b01822e640618b870242004c5be415b8f1e07440d48135026e1e34205878b0f0e0f5c04487910f2a02c45d2817b0dd219ec58c80050ea6052c4ff81a701521d2c0cc80cf0442056c04c41a792121e1c3c6840303a22a6c47881bd137e03e40a082d7090e271c4e989db045a10fc24a898b12f2028c3c582b305d62a443c8817b05ea08dc56c80e502760d0410c8aef060210dc0c78ae315ee02c43cc83e904a211e413b81a70132145c13e8a8704ca0c7c1a382c306460cac01b41a78f0e1ba456c85f116fe0eec1fa803482b700042f8840905ba0952083c1350629039e09a8106806b2b8c0de80f902820b5c24389c713b610fc0728a9b092a04ec1a0821915de08dc1808af705120d1c20b831f16062c1436582be800b) (q (ReplayFast.packedGroup 6 0x1e3c099878d0f160acc4bc898b13fa23cc166807716fe1e6456c8a9b0f222a1c018845906ce012400680c306460a8c18f8021009d0216147804c80e30134147879280b3012402c404d809a1e5202cc04f0546030a026c799009a071a00bca8715360f34577879116fe1e6456c82d7090e005c0728043007a0d5421b846906ce012406182a3009e01445c98b9507920f141af8058809b00543bd878e807b0f34577803c80531e2404480f100520132030c03f013e046a00ac0150f2a1dec042403d80e2018401e408783d6021a02cc3f900b1021e28f87930eb2051c1294085816a1e22041c78b12f20a92025c1a305a100563cd879907c20c4418581c7002a0b1414d8409024e0e241c7878908de07440da82410096038a034c9d300d20b6a02ac02100a900f65778ad90f260ebc0f1803d055900ae3c98671005501de3c4890907ba055a038cad905be0f3402fcad90f260ebc0f1805f00f5015e244805680d70e4410880c680d3091c4c5878d0f1625e4159848902f9019620d82d506090176183843880b7013c0288077078900c656c801315ee00c202cc15508f5015e11d82da80632b640184045857a0bba01bc03707f60112018c05700ca00c2009ca9b0025015e56c8793082e126c018ca9b053e1e42000c0010f1100b601684a700610156190835080a70d2405383c480a32e7c256404f973a12b2024cba505f50116091830080870864180403782460d3201ac0ed047100c60768ae4805b0f6c572401b80b6015a00cc1630681005e243813b0681000600b8799027a0002006cb7f16e62e1c5cf8149017900163c585cb08060e141e140038f261d8c33c827e8003005c3cc83e100361e3c0e88001011206d415584250622000c002878f0112074405b8159015a1262001c085017e0032000c00100aa005c00d878f03a21e641f087930f0e0c443c58105005a00c400d878f002e1e64188802d0f260414000878b07c2093c0bf80550f0e1d4c00c835704560e440648795020e08d4374806907a203dc28e83c30006100c04d81c5040e0be414c81f103dd00c6013830b07ae00d41c0879504de100c00286e9078603242234001802e006c3c781d10f320f843c9878706221e2c08281a1005a174401887970f2a1ba40c085f1008a00dc058851f0ba21e4c238878f0176068c000805304cd00de3c8822b019200dc0214045804e0c2c0af81ae80631e3c18881d107c20934073829900ba02bc035402b8ba21ba4021401b802e1e641f08089062200ac00b81e10f1a1e1c2e48799062202241f08793036e06843ca831b0dd206b400f82b90f2e056400d819707fe089c3c5402b85560014178822b07220c9c1ba831b03360dec15c8099007e03341368228803b1e641888791010a02fc00e401b80361e2a00ec391064e061a00dc7870f2611c412a80590749005e3cd80170ef61e5200bc79900361e2400b8019800a1e3c0978393024e0c4c028401793fe23c44bc81cb037a0734243801b15361e2c3cc878f0f0e00743cd87910f121e5402785d10d0a1bcc23886e900e2020c3cb802b0f1a0acc4c580a304f612540f68341009207f40fc8b6913a60aa45d28b1916fe005c022801901d2021c3cc80310f11021e56c83d506762b8c17a816f1211020e3cd875908e217443c7851f010e014c0d1808b0ba21e3c28f81d10f361d64029811d00020dac05583ef025a033c1718083076d022e05581090f19021e3a385a10b3e1144041c5f101c101c63ca8787094601c2035c083016d014e23282750346114a027c7990f121e4c018c1f3006100063c781d1019614f401a815d0362112c0a780af032e0004045809080371e6400d828b0f2d010e3c98471021a09a40df40378f1e07443c583910196025200dc79b0f1e1e64115878b0f1200dc159801d00a607444ff81bd12f2072c0e6848703da0a2c5b38391174a2dfc3c38095025e262c051827b01d61e5458c806b05521d4c374804f137e0bac548820f056a005c00d87990f1e010c3c4401b95b201a4121834906762b8c109848b150e087c0f580f505c9005e00b801a809f1e543c3806b0dd21e6c3a987770ee61e643c4878f03a20e441158095057600dc00e80530f1611c428f85d104f2013c3c7879900861e22027c357078601a406e840707a2111c2f886b5009e1cc422880930b5e0f2a035c78f0f321e243c9804380d607cc00640378f1a0464021402197262e541e48110803b1e6c00e81df0f2900763cc801d0f121e6c18d80370112074421283e9004208bc05780b680431e6400e87970f0e021c3c4879b0f2a19ec01b81fd05fe0dfc0e88375085a085a00ec7990f1202240108087012e1e543cd878701661e240e8879907d20bc411580d3037a00843cc8165039a1e2c1458b6704561e2417881d107d2274c043809716321e545d28ad915de2dfc3cd8787063603044ff89bf03da121c155822d04a211e44e3801d032a276c0e18189045203ac54880390432090c16780d1067d02ce3c880b301821e2a069c21508f2079a060c5d10eb211c428f80bb034606d205dc0dd016217c422840978f36025c18d878e812f1e243cc80bb05560302006c22b07220bc4204810706e202bc04b803f001a08f411440c1854e001205dc7890f3207cc3cd83e901120744212831b015e02da028c0510009021e3cd87930f12) (ReplayFast.packedGroup 5 0xf601480da807700a40cd403980520c2a018c7930dd20e2c0dc402b850a01f413b400380060002014c0010f121e543bd80b4804b09bc1e08309011e0892011c0010f2a1e2401181bb014202a41208325005e04dc18e877b0619008e05a8788803b06ec02083aa800b09bc002401b87c205fa00cc00d0529005600a80b50f1100563cd877b0f29002e037878d13160acc02b40038f1200543c781330f1a000c29f878a80130e3c0044003802a1e3c3cc877b003e0054001800b003600743cc86e50f2e0a0400c838c8043019457b843708d20d9c02480c30546013c0298050803b00543c783b5058d006e00a878f07c61e4c147877b040500662d485ab02a500364c580830f19002e0788799001a0224023800b06d201840cc400b8056002c3cb80190f320f840f4401980061e4c07880150f1e1e640068089003a0c440e0824b00f200640118025013e0db41b780d706fa060c089400b80162d9c015801b0f320f840f4400b802a1e3c099800316fe0034577801d0056006c005401981e2022402383e10332103c04e802880171e3c3ba8ad90f26262c3c6800b13fa242412381ff090e006454d861b0bba175c410878b05820a340408069059a1ccc21880e508fa004c0fd807b0086017c57b85670aca05840c5802080371e4c00180f1002a1e3c3cc800d0112011c00e81c104b201d412580790062009400d802300b9006e3c9878b0036021a018c089053900ae0cf8798804311a41b3804901860a8c0278273049207d2006c00d00420a443cb40218f3200341c883110f320f84078800300760bc4044806108020844193819900720f1c0ec87930ce21d8c112400d802a1e3c3cc80030f2208140cf87928007005400187950f1e1dec3cd4003809a000c3c4809905e20a64115879903aa06741d481170706066421180df01a9000e3ca80150f1e1e6400187970ef6007a001c79907c22a6c543801513fa1e3c099898b12f203ec3c6878b056602340ff848708c203bc106808515b2274c038879100422bbc1628b190ef6206c00180a305c20f34072803d006e10dc0c78b7f150e00543c7813313161e34166800d00622c0c58282d308b21b441b3834900b1000e28f87630f1e171c23880030162072422e804a804300543c781330f1a0214038879105521dec40d8775163200844798a87002a1e3c07789fd0266262c4bc80fb0f1a1e2c159808d03fe121c1068ad913a62a6c4848069079a03940c982cd00ee0bbc20d8437031e00ac0928b6680572dfc3cc8a9b0f222a1c23483670092030c151804f00aa0142010c7630f1e1e2c29f84710056000c05884070e620a840e4400d802a))) (q (q (ReplayFast.packedGroup 4 0x9e0008799062200a43c781bb004e06ac09a803a804f009c014c02900be1e4a014c00b040a1e441158799075208fc0278788804727f44bc890900de1e5400189bf0041005e22c836700b600a2009c00100c6008a005c7990f160f7c3ca8003062200f41478793009200043c48063005e008c14c89fd137e24240ee80f9163201545b3825d0016005c4fe879100921e5400189bf12f2002c009402f8f120bc4108800100c60f7c188819d059600f414c802f009a108c119803f00fe0654114402f86220e440178126809f01ac3c8404980b21e5a023c06500da1e4a005c00b0f1500e616f8192805b2a6c3c881e5005a019421b832d0052013c18c80390891010e03282ef0073017c56c402595b61e4c10e81928043274c1734005800a00e2009c98b0f320f7c188803d051e1e4c3ca81a50f1e2424244820515de000c4df820913fa04ec16b848701d62b6458c878d05662dfc072804306aa0bac0098047004a0082020c3e3008e01040cc812b022a08c4081402980520122005c979001500a606180290545005e0148016804300a401040498052012200fc029003d017e01482c680bb00a412f40598052049202bc02904d5009e014802680ab00a407e40538052019a028c02906050136014819a809700a410d404780520ae2020c029070d) (ReplayFast.packedGroup 3 0xc4df820905ae121c4bc84890032004c0048799062201743c7800b0f2a1e4c338800480131e543c780030092003c543800d02020834062800b137e2c6454d83cd0f320024188805c80131e4c56c82a90ce20b7c01c803100a20bac00d83e1003e010c5b38437031e00b4004802a80330acc3c5400d804624243ca8003137e274c116800d1212002c3ca80030de60064000400d8f2225e40378021073a27fc14a8399001900163c987950dd21e2c29f800b00920c441f080c9000900664bc806f137e274c116801d073a0062008c79300e60a3c005879301720f041578056801f00a43c78027000204dc008800f0149)) (q (ReplayFast.packedGroup 2 0x22402040038002000c4fe8012800700440078a87001a00143c582b30f2a000c4c5897902ce0af44df820912120b5c243820b006a0404106800911e60f7458c879916fe002c21b818f002e08b402f8ad9008a11244e9800680170c44006800f150e011c02283df00962b62004c03700490016484898b0f2a) (ReplayFast.packedGroup 1 0x400a8799000a000c3c6831107be00f414c84a9027d001614d80530f31000e3c48003000200cc031825b03b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000440000000000040000040000000040008000480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000440000000000040000040000000040008000480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000440000000000040000040000000040008000480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 107, 122, 158, 182, 230, 234, 251] 0x8000440000000000040000040000000040008000480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
