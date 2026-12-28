import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd219431825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1422741081d)) (.fork (leaf 0x1722d459835) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104177) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43683d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a62cc49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2bb)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5b036)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1171a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52835) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19626c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba15426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bf)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161f5)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63746d89b)) (.fork (leaf 0x13a2444688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2d459835) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x115195) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18bf102ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10915f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104151) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bd)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c841) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1131c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b9)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1962ac45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43b859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462855)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c23827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x63e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1101a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1101b9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(finish h)⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141214cc54116462d92142c96b05090a364dd89b716fd0a2e1e483af05130da41b58190850f05c44a3828592de0662141c75f04fa2dbc20784dd09610a065b2853f012a08ca13fc6f313fa1b3213ec76518321d7a13dc11b023a065213ccbd50f7d09de57e8aeb0a1509d65898b6c84e7241c485819284e32d9411e8bbd047109be1f38b6d12d625920b8cb6b128605c44a3426d86c20d740c8426b8de21bcc5b2853f16dd09a61b383650321099e27284b084cb0cf41a1819484c740bc81f4113822639aa130c1131cd1097e0898e6684bb044c732425b8226398a0dbc1b71b0109560db8d7e84a306dc6be424d836e35ea11fc1b71af107060e08d72846307046b8422f838235ba116c1c11ad908ae0e08d6a838b07146aa4229838a354a113c1c51aa108960e28d4e844707146a642218016351210fc1e319dd08760f18cec841f078c675420d83c633a2105c1c3199907260e48cbc8413072465d41cd839a32ba0f3c1cd195906f664f81e7037a3242103c1e71919080e57585ed0f7d08065b78b13115629020ffc3c1075d07f63b28c030ec507e6376876283ef1da436c873683e306742f289130bb507be0888b628227397c0008e6080532d8c0868029022500ce5b4831900660c820f2c73717fa1cd20ebccc5198e02362f7808d16d5071e3028b6c838b35240cf8d4a8383359c6b481638df21bec5b2816316dd06ee6ab8bb71ab106e66c187191b0906de6ba81a31aed06d631a8b6681ef34d46998bb11a11032e68e80f71a3d002e0058d2f1a3a347c07f800b03c2078c69780cb19be33bc680800b03c6070c69780cb1a62345468b8d0919fa33b40f78cdc81ff33cc5d78cf48197347c68e8cd51742335a005c1f10196078c67881e119c6075c66981c9198603fc0db81b9037607040da800b207a40ec629400b801631820dac1b518dd07060e28c788377070464341b98376325a0dbc1b7194d03fe0e38cb48197078c0f081c3039207346828d0719e633d46778cdf19c2335466b8ccf197a32bc07f81bd0372323c6488c8b18fe032c63e40ff993e326464d80ff03c907c60f181e10386346468d8d0903da34046778ce103df33346628b9b198d07b66848cf3175233d20f3c1e718f6066c63e41e7837231fa0f2c68516c5078e67281a119cd07860e181d719a1070e0f081e3038606f40dc8ca11946326c6478c91191631fc0638c7c83c7073465841e1839232fa0ebc1d7039a071c65941d7839233020e6cca9000632aa0e4ccb7033a32e20e3c1b7038632920dbc1bb036e32520ddc1c1037632120e0c1c5038231da0e2c1c5038e40ec81c8c50838f002c62f41c5836a31b20e1c1b7037a324a0dbc1bb036e320a0ddc1c1037631d20e0c1c1038640e481b8c4e8387002c62e41c1836a31aa0dec1b7037232020dbc1bb036e31ca0ddc1bb037a40dc81a8c4c837b002c62d41bb836a31a20dcc1b718e206e40dd9033206231220ddc00b18ad06e60da8c64836f06dc0dc90352066312a0dcc00b18b106de63381b596be318a005cb5b18a900260048bfb001506ce0048bf9001506c60048bf7001506a60048bf5001506960048be90015001e0048bdb001500160028b8f000d068e0028b8d000d06860028b8b000d000e0028b89000d00060008b870005067e0008b85000506760008b830005066e0008b81000506665b08b5d16f506565af8b5b16f1064e5ae8b6116ed06465ad8b5f16e906365a5800a83132d1c0054187967a002a0c1cb3b001505f654c800a82f727ac00541799186001a0bbc8c1000d05d645f800682e722f400341719176001a0b7c8b9000d05b645b800682d722d400341699166001a0b3c8b1000d0596443800282bb221400141599106000a0abc87d000505563878006828b1c3400341438e16001a09fc709000d04f6382800682771c0c00341398e02001a09bc6c3000504d63608002824b187400341198c36001a085c619000d042630b8006820f185400341058c26001a081c611000d0406307800681fb183400340fb8ba6000a078c5d1000503b62e7800281d3172c00140e58b8a001a070c5c3000d03762e0800681b716f400340d98b76001a06bc5b9000d03562db800681a716d400340d18b66001a067c58d000503362c480028197161400140c78b06000a061c0070b020012060c0070afe001205ec0070afa001205cc0070af60012059c0070af20012055c0070aee0012054c0030aea0002053c0030ae60002052c0030ae20002051c0030ade0002050c0030ada000204fc0030ad6000204ec5610011026e2ae800881330fd40044091860e0012045c30500090206181800480fb0c04002407785fe001203ac2fd000901ce17d800480e30b44000406f859a0002035c179000901a60b9800480cf05bc002406582da0012031c1390001018609b800080bf02ac002405d814e001202cc0a50009014e0508004809f0274002404d81360012025c0990009011e03b8000808b01bc000403d80d6001201cc069000900ce0328004805b018c002402b80c20012014c05f0009009e02e8004804b00b4000402380560002010c0290001007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x34340e68cf3036a33d205bc54b041e347c68e80ff041e34742a580b7039a343c67b820d0992075c10481e709da081c6448b93191503fe6848d0d01fe073205bccf3016e33d21f6cf2307da3c922accb671056308441743f196ce210c1f84557819203140c84555907e17b433b42a196da22ac15045539b6a1dc46db4407880e06420fcc76903f1154613e81390eda06622a7c983130e2dfa276c4ed1939083e1078d2689cf139c801454d89ce40022a5c20f1a51075e0eb8cc88993132466c4439848a090c5b4819505c610e41904549842e2ee410d454787922da229dcecf068a3b4229cce070fde382229bcf2312e23c9203bcb69063201dc18d453590be168c3b245318efa07540cc8005032914a672281e11c85149e70a8e171c0e38246fd8bd71be5148e3ec8b648a3f0eb45d383b6863b0c745b4451390be20a226eca8d09ba2dba280c16108f913ee5b4832117220c72278c2e7071113be144850e890f136c253439b85ce14bc22542af92da25a45bf42219212243414d421d85c6121c227420b85ce146c22541ed96ca090411d41e396ca180c15741e190c62d9a0e2c6030d21070e37b875a8383054c20041bb873625c45b541b7880612ec22540cb83361642005c1bb09de06dc0e081c91aca071410e820b0016070c0f081e31a8a34cc6a38cf303da032c67a8d350c92331a065cccd19c2032c67a8cf31a6a34cc66a8cd701ea19fc5b140cb99de33746768d031a2a032c695420b841633f411080f71a21087611080f7043a3454696800b1a8d13be0dc8d8e837736846cf84ef03763642277c1c91ac208c412a8229837236320e4c22909de083c69681c9043a345a277cd43041e349c68e8d1f1a8234d45d98d32841f07246898d1103da07360de8cf8839306f41058cfe837b083c27784f10392073427681bc89e3075c66544ef8992336a276cc990b62326a275ce51000e394a1f3ce8b000a3a321a3c34716c63d741f38f5e868f3d741a38f5e89d33f4c1ff8fd489cf3ffc28f8ffc89cb407c0d99020843f409c0049028843b082c681821f0992078466f420b843a13940eb820a89cb132466e44e196da39f44568e7e89ab08cc5b244cb87f60aca264ccd5012e335a263cd331a6a1aec35a819885732d9437b885b057112fe2cb8672895b0664252c1a10329128e2cc873889431bb43b0449b8002126a24ac8f50929126e16e82d487a30f2c1e083d10ced125647d8198891f058c04b87d504650d561aa8b68891b1d7c09c80e5033111fe4a08b6a82731d6c09c875e88f30d5c1a6819488d7219c378875a847b08f45b2446796e21364258446596c61a54214845f8d42066221ccb690482090c1238195069210e45be445983b2076c0c8444996d20c840198453089602440348194888f12dc2608b7c88872df41548241047111064558964887f2dc42628185095108665ce8218887b090c0a6821a81e709ec0ca803b01e510ee0af823288732da425b834b064110de0ed8078886b02d45b14433897a10142254431890e12240ca442d883610640c8442b96d6251c617894888532d8c34a81010d21109e132831a884b250c5b5442396da2594163895a80cb08cc11c8065084309140ca441f8d6e1ae45bf441d94aa29445278a5303321ac420bc6b316fd10567d98a571f6910464c289890331100610a8b9904310ffe25f8b7087ef12a45b843f5881212a21f9cb650a0613f411942b792520ada1f8cb670e361e9441543eb96ce210c1f543ef908620aa1f6c98112f606621f5cb670e2a189442f82f687d314bc1c443e394b2297c5bf43db962604144b2403180622da21ebc95f16d90f462f48b6a879f36ec6e843bb9c0e092470443b592ca301c4af4115822a2d8a1d4cb670e2a20ca1d2cb71081e13641c5439d92962daa162c40305890e665b8840f09b60e2a1cac9651812258a1c9c71b071f1b54366438b894e2dc21c3cfe703523fa2163c105058d0e0e7d98fb514ca299c0cc432d96da22ac589832c822f045c5b1438196da274c151411196c62e7c08841c787622f941d64097812e071c5b1437f9de63c221becf6b034a3db21add00906b50dee5f3850a86e71f8c5b243718806141a1b7c91b124a0eb2180c30120250d6e180901086b329445278b7e868f27845b64341961a2c145bf433f87fa0c5a19dc50d179e141219aca4716dd0cce34b8bff0d310c0e589830285f70bec5b243318c42176a196c2e112b50cae3c786cc864f148428443178a7e0b1217ccb1f05f10c4638a88530ed61d8a184c76b0ede2dfa183cfb309163ed2182c8f1180623ba181c8ab12b50c0680681b1201d0bfe37b8a4085eb0bd45b142fd8f4e1e940c942fb962a0be637b87d885c3248c17042f7905a30b441942f58d22302c34942f38f461e840c942f196da273c4b142e19242064a169c11903310b463988c1d0e5d0b3e5838b0f16fd0b3645288e68597113c5f08450858b077416242c782f20662143c28716d50b1628e850a85872dbc14f8200857f1c9439581fc8577217c41642b996ca1e7458a87d8856f249c0c942b58362154a04bc09716ca181c5b642b38896114c034848703290ac64ad816b12c10abe5b28b170fb10ab63bf878305090aae379875a854b2db4454895a8547258c61a896085432db4589890912b50a7e4fd89fd03250a76207829b8a7e) (ReplayFast.packedGroup 6 0x2f142b94405880a101a32ec85510720bda32cc2db05a9195629081eb0a1119265b5852101060e22321c1f503e707cc0c8463d96d200dc31e464181120e2231ecb6905ce133418c46398a36143a1fac4bb07e918d601a81970aed18b631b85628c5327dc4fc81928c4727dc0b2c8a50b6505660ac81650b1d0ba61748b688c432d9c38a883d0ad1119e25d8b7107f6119a2f0cf8d1f5117667c68fa284bb3dfc7a9825c8b9f3ca479e45cd9dfa3c622e5cefd1e25172676a8eea8b8f082475f45c59d563afa275ceab1d89138627584e08b87383471145c19c1a38a22dfc4431bed15966f08df68a8337846fe422b84563742298cd951b5906e60dc8da68a5336546d344e989d2173c79544e987ce173478a43e787ce172c77f43e784b61724776425b845a171c76b422d841214a4760420987ce0824116825b1ce90f9e1f38eac841313a410485c51c7513a627385c31c49139e25685c11c1d12b622185bf1bf1110e22185651bc5110e11585411ba508fe5e7851916ca1454221422b845608fc6de422b837208ac6d441b9844606e46cb402f8336015c017435786ae23e4481834d095913963bb81cf0a610cae38f89f5033e1bcc36b832a8663248c2f0819d0f2e17fc1984393833e27e43d28392837b06f42ec41e7837a348c0f384e91a75088e0de822309ca34921c3c38709cd17462e884e68bab0e1c2ea461f8ba2175230ecfb11f85186e7d78fc28c333ec47e046179f5e3f0230acf871f35184e7c38f988c233d24130460f9e3e3cda306cf211e69182e78f8f348c133bcc78546079d963b82302cecd1dc117f67668ee28bef094475b41139c5e044a2f9ce31022517c67028e188bdf380c70c45df9c0a386a2eecdd91bd9002e0058dc88bb7002c6e345d99a46088a0dec5d9037a33ea2ecccf71a1d087e80b821e84ab405410f4231a02e406a114d015203502de05b8db0840f02dc6d7400b816e002c6d941c9840e366205bc5d90452095411880b70392358a2ecc2071b39175e1038d9a843f406410f4301a0160c02273cffb09cd17567fc84e68a9b3fdc2a645d39fea15321c3cfd1070d17467e7838689db3f3427644c99f9613b21becfc7099109867ad826084bf3d6412f43479eae0df41a38f6486fb0df47b945cf9e22173677d85cb9dd2172676985c79d7a14a61f38ea884a339ec128424d9cf20932117ce77045d1386739822c87cf096c29483e71ce2138474043e787ce3a3a294ce991d35044e7208112844b38fc112420d9c7a0832275ce390411096e2e2825b09d638dc2948e4689d713ac72a45c59c42170e70585c19bea16fe6ef85659b9e15066dc823f9b4a08ae0dc8d92844734e40f341b989d206e411f822b1ab634dc11141b98372361a274cd2109cb33dc68541d79916075a131cc8903ad087e131821f09ca409210fc21f2059098e13184e909ca408a274c21f20550e1e1c38fe509d23f6a1c3c3871fdd13b62768fe309d23f62276c3871fd913262648fe109d23f5a264c3871fd5098613083471ed109861be8f7684bf097c1a38f6684bf0df47ba425d84ba0d1c7b1425d86fa3dc2128c25104ba1384744425d87ce3a5a128ce991d450936126825109c23a1a128c3e71d29093674c8ea0845f08bc12684e11d0909361f38e92845f3a6474f422d845a08bc2708e82845f0f9c748422d9d323a72089c113045a14a4727422d89d63972112c261044a14a4726422589d6396a106c25f041a14a4725420d89d63962104c25d041214a4724420989d6395a103c20704a202dc6af822e840f06e46c541e783ce093411682251ab9079e0dc8d8883af083426481d70412079c10384ec894f3f7426e8fde894727745b644a18a7e15042208b6e80cb01945b24437833a025421b443d8002231c4538888883f1da42504079833a01fc03c43d187920f4210cc76d094502be0ce80af012a01e20a6c243029a086421e438f833e0e3a20eca4f14a2107c20e423396ca11b4238823284ff067c13f43df894e2dc20f8c6450f2207c2004c4df00120f7c2b245bd8cea301433d41158bd606843fc89870c3d0446088811485630ac45b642f785ee2d9a056c1a1015911d623a8b6e8b771f845b245b98fba2d922dbc7df16c916d63ed8b6487130e245b545b3800222220d4c1a9153916865218b6e8b3b292c5b74595948a2dba0d8c1b1164d164600288c48b1f29045b7455b94922dba0d9c1b30ab516364178b668b1720ac5b345898342187a2c3c94916d516164b18b6c8b0725745b6458192ca2db22bfc94516d50b5600082d48afb251c5b541a5834a27ba0a0c19f02810e361c68b6a87230e445b543f9834a0fe22bdc1a30e2115e60ce807886330c645b44577833600ba23bc47716dd11f623e8b6e88f711ec5b7406d800601b2257c4af16e112a62548b70895712ac5b84575833e1b3211bc23716c908e611c8b64846b08d45b242c9800e0b2211dc23b16c90c861908b68863f0c7c5b4431b86362da22b9c4b116e115c60d98b448adf25845b6456d92b62db22b5c009169d15a64188b66821f043c5b1410d821a2d8a2b3c69716c50a8e1518b6c8ac706742ed45618d362d8a2afc69116c5157634c8b628a9720cc5b342278d2a2d8a107c82d16cd07364148b6681ff00242b2404180822da205bc227016e34f407b8d331a6a34fc3538d1f1a46))) (q (ReplayFast.packedGroup 6 0xa145b64889812e0f5a443c9cf0ad9221626e84d916de2c4c2ce43ef96ce1a041f7487b8146027c43d8b6691072174291443988722da22cacb6f0b3a30642ca488180a2044243fc265063921f641f85ed0ce510e633f803b087121ee41e86810b1521e63c98aeb15b121de3ce8b1515b121d64b88b6c884f109c5b4487385d206dc5b4487180060662437cb6905ce1122436c8a90b6521ae5b3882b0ad21e7411bcb6504762e7c11b42938526084a434c14b089521961e9883090c72d9c3c9883d0ab1216654582008883273c22048578e2a0aea420c84116cd21464f8884996262b62420c85b0c4101360f7804d021920ce75d8edb1d4e17120eac3c506c60eba0e7cdb51b6e073c0ea819488bf1a7c22f483196d20b9c25d8318824316bc113411f823e04845be43718a360dc21cdc4bb07351956418841b0caa10b2418c5210a1614340f482688cab09a432a482f8a3a1ed2416c26d0e1520ae0f0885b047520a62908388857718fc15d482783460662412c1b50a95208e5b58aeb0fa11f8e5b587c90afd1ec65b38633166a1562131c2630f611f86312854a8e07098c38145d184c61742308c7e10c2109763f187e104b90df6131837c868f1f841a345d7894e175a270c74709c10826253874703ae0824762422f8e8e08ba273c4a703ae139c714424d8e8e09322fbc7470bed081e25382068393129c0e440b7894e02da1f3c1d70e8e129c1f38f12845b129c3a381d70459171e0eb84a70e8e171a2dfc4a703ae16fa256c4a703ae12b212dc1d7094e1d1c12d8eea8373075c25381b8903f075c25384e71c4508ae25381d70455088e25381d7044503de25381d701ed110e25381d7088637f22eec00b0bb9187e131861e870f098c1c345d584c61752276c26309d9132613184c88c2b1f8c30a46138fc6184a12fc7e104bd09863f08f4b04c120763f18f8290371f8c7c248198c5618bc0c945438a86135c1f282c101fd205e0af81408a27144c5b3481582c208ea409c3fb16dd203e1dd8e1488cb2d8c05c85a308c9201e10c85990eda201a405c739100f305439943579d9e0d5c76847cd937a1f323ffcb69006a19fa3fec5af1516239a138c1e110b62d940ee82708ff7381c12c8e088fef17ec1eb47f396ca2c5437b85ba8d4f34d43538d328fdf18a40c9888f14511fb65b6896f020215ba3f5c89303311f9e2cb884b0e611f7e2548bf109550e161748385011a10923c0c78116d9176e2da8c230a45124e52b849316dd002e25385db0fce368c0e587df00151f9e103800a8397072c6c847e396e23de42048f7a894f355c0a98d5884c7129c5b841d783ae166c13147e19e9e0f547a647df839202da3eecac7156e163a3edca7314e206620b6c16d0ab51f6658b8b230a191f4e0ba81690b01159e2b380d30abd1f465b582e90f9b17b421247c9980a0e723e3c17502de15fa3e2cb630332169423247c3915629321eac7c307aa2da23e1c9c716d50bd65b1860305e91d763b486ed0eb905b60b6858e8f7b12f425447bb8ed21bac0fe47b98c061f923dac53f0a1d12d625a8b7c8e3b1da40cc41058ada1c742c0810503311a1634287108f672db458b86030ad91ec67d6861d0e061eae7de8fbf060e3e747d346858b4e1a120f3cfa71f7106f670387f11c1103de0de80f703cd1ea67578ec28f47212c101478d9f6629cc7da41cb9b6a072c6db474596da1d145b2478596da0a141da82a3114617e40cc47838dda156c0a28762876b0ed45b6478192de17e42b7477f9f223e9a129c7f30331021604282530a911de6114825481ab070c37b80d48ee336d43be8db68ecf37746f2475996ca1bac3b1814306e51d5e5b286eb0b76050c3b147558a3a143a3a8ce070fe63822208cf2308223c92084c125021215f23a7c15108a116de2db813b0a451d3615785808e9723ac61888ec8e231c445b647479cda0ba473747458bf615bc09285b68907121424147418b0204142b646cf8d9e15d206ac0d50ec51cfe2d78b628e5f15d40c9472d83320a1444f89668e573c6c79840e581ca035c3b24727817202ac06b848c8e4b0f845b1472389b215ca38ecb6d113e16040ba88f08e231c34142856e8e1f227c478470d96da30242fd86e88e170f141d747098e62036c39b47079f563ef2382c3e10a3d06ee0dd81948e07187c26483010ba608a41ad82548907120c5be47018fd6066237fc16308e91bf638987170325101e2038b708df704142fd84a116c90b4e5b68b630c0615bc15882d30acd1be62f5894c8dcb2d8c4ed86e48dd32db41428199113e1602372cb630c0616bc2af46e396ca1bac3f485ba827b055409e85ba8dc3158460382268d9b2dc425e83f68d972d8c34f85f90acd1b2629085068d8f17b442586728d33210c34c46c5920223f45bf46c38d3e179c33b46c1907a0ea2357c0bb017e0642356c89108791aae5b484c5007e0c62354c237177608e234dc1930d26032a34cc71510691a5e26e84aa8b1b073460f858c8d2b2a2c0e146938e421c7c0c946918e4612a2345c18503211a2620e86610b3216f2343ca850ede1d7a342c8e711d605a424646818e3a1c6c0c9467f86362f7c18f466f8206042c2b3438f8e360e3a335c5e90d3e19da334c9f313ea064a333c4bb080d19961b98c1b0b6d197e4f9865e8cc3294c52a81988cbf223c21e44078952) (q (ReplayFast.packedGroup 6 0x100c229424f9c0e093c70449c9880614743a7417982d605e42ca49c787c202d41d8458396da0f5c61e858293832dc42018666933718cc4cd45b3832622c42d949bf86da0eb24ddc4210479088e11189b999e633d40da49b79bce37ec4b1416782ce05cc2ca49b3903a3b1a4d8c5ed08fd26b628d840306e22f4c286426787fe099a3a7c4bd0e9d26ae4308a890ad5269e5f78508934b1e3c3c881928447088c07b86a71a3d267e5b78b650dee2a2c0b6499b9086083a4ccc4c509550cd619a8c350ab5265e0c781970511264e0c5818505110fe620788b4825b04b41a783f8843b0b8c10e8bb908a524d61de893485cb065417282b293232d9c41f8558931f2d9c3c98558931b3b3c23c8ed0931708347088e26904f3b3c4138ed0931323847c84987865e0c723e6c7cd16d505260a4844a80b30e2402c8390930b2dac2f68984841b206c10644e190361382112c81b044917ce40d85f28227206c089422d903608b22e3c81b0b8d096e40d825a930b2dac575842484c73e745b783471f56098c30e8f910e063e2420a8fbc9307032402a857692ff053c24484508ecf385429385390ecd12462488493032910262048b7083e71434285804703e523f62d388fc92ef0a6429f85a092eb1bb43b987628eb32d943ac8c090ead25ce5b6889f12d60e5209cc5af10be04e24b2cecf12063b424b1c3bb1c211b96372886716c5146628c81b292c323242d688e692bf2dbc2c78c430b411b063c38b6710b6210460886c092bb169c48188e892b73e7422e8f9e92b3005c008828892ab2db44b780fd0add254640d8f9d16de15047088e27041a3abc7618ed91dde3c0478b8f2d11c20d1c7d5861d0aca170c27085c50b92172c2e78f931f4e3efc264838706021de41ad854d06fa17667dc8fbb082a3e242ec494f95ce21421d2cb710c6e2f041d247818f021ba24a6c839108a2dfa4a5c6f3058525262d3876d0ebd233e467848c913322645b549478b2e064a4a2cb6d050a24dc2fd82a2928306dc25d806980d2114a49cc71907ed157e2ff855e91332264143487796d625ac49c46d58142029438986d50de2250241bcb3510ed1e5e123824116f9056e5b2824302b608da3cac83710a615a2335c7950f2e064a30ac61517fa19aa358c6b10d6e0e0a40dce35109e38ca05bc81b016e250c6d540b7816e370a4a1cdb51b6e2f246d149418c521cba385c35f0e15205e52a8b6b0cc217a4143472381ba0662209c1d90826205a31dc4dd09b2156a176c2ed05a918de20787228bc718dc31d81928ac7178c2b1405d96da15b461c858280a7128c4e783b680970654210808700a6017402580ac927f15f449ec3cb16d119d62d7867492771da436d8736915b22b45b645f18be2032a49cc8930fc524de5b682850332228c2c04935878e2df2499c3c1076d19d643381c28c2b17a434f867885eb2d8c4ed82f48be3010c5b445df8be2177c7038e091bfe37cc5eb8df0820f19d408386728c2714cc57388b484c3098430a422f84c2184a106c20d045d081e1038dc2903702dc6e24615903618521a3c81b1f2d09461a38f291e850936126874704a23ae2498c24d1d6920761268eb2868f0d1c40e425f9e8e097a2a2cb6d164615145b247ef95ce1fba3c1c78316dd19065b5852f0c8121ce44788728fc32d9c42f87e088cb02cc232481396e22a4c54588130ae5215631288550d46089a356c9f30d5924be3608b668c472484311462d8f221794316465d8cba2d9a333c66716e112c626e84b08a032dbc29f8500904f23e423c8903104d21c624f88708f9305bc5b581750f921f1a2c6c58d16cd19fe33f8b688cbf243c32f446788ce2dc2298c5d70a6124ae0cf81908bb7176c5b24929885a141a493c42d05a92496319885b0f3a1a621cac39516d9248e5b8891f897612a248bcb35136924567a2825e92272db44848b170add24062cd831891ff05b40cc48fd8eda1d82367c6e70d9d102e205840d03210ee61f083b88c23184430948f59d4e3aba477c41516dd0e7e1cf8b6d0a6e2daa025c04b009e085a475c8c71192236a471cf2d11c320747a0834691bf2d9c00f8019041e162c0f08c2900ca024c5b246a99086236202fc01f00322d9421080930d51017602c805f042d014e029805d042d237633b8bfd0cf11c763b6871c91b71e6c3cc8192873f3c8c1cf8f24825334d469981290d4e2d8a2b8caf70ae123661078c290b15235e183838316dd0d5676783551da10d467688ecf06a22da246acecf17c63b422e7c5cf04b923165b3871510b615a2461c91f16d91c3e4e7870e91832d8c4eb855e917f26f44da48bd96ce0734606856891772d946f88539117337ec70847cd95d61f3223ec7cd16d51086121842088eb0d7c290850e80eb11d403a847c916f1da43758762916b14fc0ee850a91672d942b385b705a50be617c8b649163246448e8192915f00d418c44cb8a5e0b9426544b5897212d2293ce170a4e37c46fd40e581ca0662199c33316c522762d687170b2e032a43ac1bd0ea2066215dc2bb16cd21265b4831d17ba0c6a21cc29f10910ad643a82b4884f2da425d842683a710e425d8b6883a307440e98b7c90e3122c24e8b6f032a2994438489b90363e5244cc5e90331225e5b784db08e912462488a5716dd225632386450325224604b856c90f72d9c323887a911b) (ReplayFast.packedGroup 6 0x3cb47868f168b230a14330859103312c0617e894e88cb2d8c05c846489cf0d7c0ff42139116161a106c4e704190116022821295ff146c134850c829b19842ce404b829a14840254afd8bf21622516cfb5070628b43fb4af992de161a57ac3cf0a812bce4e78960870302f41c045c38b7e0eec2e1493386be24ca577c5a90eb51c96264837d0e492bb6264835a8b23228c44985908bb72d9458f860310ce1bdc2ed4ae59db628e2570c625152d2b7e4e185549547258c708454d9a6a04bc699435b870e0df4180854d04620d6c10f4a539a6604c455149638a7237ca24dc49b09c112967d98fb50706127c24e84a484bb098412e48a196de294c450859c863f0c9418f48f992c62d921a6c3471f55073e47c834d09c2073c24dcabb0b85102e205849a8ef33b3c76889650ef1292e45387fc91ab292c339487194ce21c2419ca3911aa20ca56bc8bb0776384256ac1a303290a9e5b282a703d92b4e71582248a330f1c28c4ad19b7e28c2230c46108ae113a272c4e51b6d2b3e76c8a38959b0cbc27d434986921e5a563c529079d2b160f481eb032108d65e58234842b08545da8216957f0f3c6f34a21944628842124abb879e159255bc54d06b517262e288270b912ace76c8a391e011e0e06a878293df095c0028874839f36d46db81cf0342104a45dcde71be222ec6fd89ee955f3c5c4714aad95ce2b62554ce2704192a9e1e78de71bf501ee03d8578954704cc5be431f863e2da228cc2950a310c7e1908b95063d23fe28e8151099a102c22547838f0623fa383c4cd14011c0e30b889b0e0e1c0a550c49d093e065254ec85b0f7512467d984911f691c3e3b486db0e6918d647c870e80ab01540588634805f00d40174577806a15da1ecc29707b21462434c51d10d12a6e57c8af516fd2a660c9862d8bfe18b254bc85f0a26309410743cd879a06ca54ac5c50b911e2e06887608f131e243c58192870302ac5b682850bf20e02549cb6907920c62514c8931451071e1d881c7127d2a3e142888b0fc52a361af89ac94ff21842b54141829605023a1c7430e391b1676786c51da129f62cc86a10b7928ae123824116d224d45154a7b8de215d2539c003084129c6251871094df2db44ed87808f93227c3e488e88aa307e40cc85a30aa129b638e876294d7128c4e643b591460ed2534cb67134a2642530c7690db21ce23fbcb6d12de1fda2b1c79b0ac5297e2ab8935076129665b786ed14ce0cd2399c76d0b321cca528ca650b2126e66d189b89497036433b4a4987ba0ef41d84a4787aa26f41d74a45937a19ca2b1c6010ac5290e1ab8ed8937306e44dc4a41850a28fe2f4842a943f18943198a1e93d7241438849cd87aa26f41d84165911e0592392c3870a9a1c924a7c909129d26e62a983ce8efb21dc44c4777911e1092209c7770efa06620a3c14708251586447862284af381c12b8e0888cb117c23285a3180e158233cc88f1349036e364867901a2036c3af46c981a603743af432986be1b22024c329076d00c601880488b8f171c2e4467181a619c24a8ca5d14c62dfa2ecc5d916d9206e447847c8ef323e40cc474781aa06622ecc8ab0bb11c96180835b0ef117665b689db0ba7180c58f805c8a2f2dbc7ce8fa70bb114462e9835a89d3144428b8b7c894f14cc57d844a84c727ac131425d93d61c944a841d78e4a26e44e6881b04ba1d1c0eb84a709d23cf2381c9eb0e05172639285c8841327344dc881b0411139e4dc89cd09cd1826392860886ff1c941bf43e78e4a26e44e6881b07cd171e4dc89cd0b8d16fe4dc89cd0b7d12b64dc89cd095906e64dc81b8903f26e44e6881e845726e44e6822a81ef26e407b43cf939a0f3a221c9cd1372110a2eec9cd0bb9002e4e6800b1bb237ba180c9eb06010d6e4f5835a94731c947774a35939a375a518c9cd1ba928be3928ef094570c8401980910841010e5b480430641289e455859c809301242bb450d8a1a2f4c2834a259642017250fcb6307c20eb250bc3af175a0eda021c3d5008505565b786ed02aa0cd250acb6f0dda295419a4a13941e0a22508c1df0ab11c063f48700941f00dc064802e941300dc4c14a0182a2147422547c58aae0eb212dcb630c4a276c36587c4845b273439289b9045a17244f6825a8fb70eec6f84491892206843ed49ff934a24ba4f7ce131bba15922e0c5c1041901ae035819493db235475d49eb96da27ac5b790051642401a4f5d0050a8a401a392cee50e4a3b945b6890d1dcd1c965b583631dcd149e700852684b306d43128725038d095e12c8257032927a65b58905137a15f24e6cdcb03be37324d8cb71098a101a407cb651be637fc407479f8a360d7c28341df96ce1e7c0ef8b649273102449c437186be0dc21e5cb6916d60edc1e589b0933f059c4e68179133e0db43f1499f93d2267c0ef851d0a0e100c5b849a7934e14124f4c9cd16d627a44848b6c889f114c5dc844e93d3059c0bc89cd0fc5279e7d38f2d1311213e42782f6939b2dc45b78b6d114616544e68b6886530ca419047438e7a1d0c0b649e591363eaa4f1c8c71192064a4e6c0c10172198453284bb139927862cd831893bf0a341ce48af87a622ba4eec2e7036d1a2e0c5868a93ab170c270489d915a1602213cb69032a00ec2134043808619ca0bbc631119222720b4c16902ee16524e6c51b05ce)))) (q (q (ReplayFast.packedGroup 6 0x214c43082ae93bf0abc4ef4b9b8de61cba219c15108652bb67ce8f931f4e145c7df8aec97332cd428647679bca203c7008766972f058c37b84d495af2dbc5458ad6972b17b44de8676972706d41d645c396c606442ab80570099110e11185d71b562b446f384430b8608325c8c557086d258e28e83fd0a0d25462568962903f37cc40f429392a23eca03fc07f0525260e4c18190971f0fec218874e8d1f025c347810c90632da41e08830971b077c3c9821490cb21945b44a2596da22ac51247db9156276c473477b8ef62dc22e0c8c711290f3e0ee8b6503be2312106c2230bae36ac5688529079e15046ee84ad041a1f6c2e044b989460f843654489829e1224226429790be1a62118c4b9052e08c2149c15105252e2e1ea8a16971324145b64b8793822da2240c14b080101a6034844a85df0bbc24046f590861bd214cc29916d92e1614487c485a7274c1694837922220da5c1c37f0c1526d64e789e3136915c653b85708acf0f241448b4085a7159c16946af8d5e0eba39bc83d0dbe1cda5c0c5eb0f7d289e2f58a268ba7174c5b64b7b93860c225bccb6d163e1fda5bbc3ff0ae50ed65b68285076a06625bacb6511b6220a4c4cf2d1312079a5b9c8431032162a10bcb7d0f2e0a4410b4b61860e3ee25afc793129d079e5b78f9f060e079a54cc27315312c3e3c3885d0a9515d60cb8b0e871f15d41c78b5d82a61142344cfc5099103762cc85bd01ba202a2dcc689083a17a446e45b58b6a16e46148b6496b707ac2834b5995f61f425abc1df0a9519be3378198933317fc2b648b98302266240acb650a7e2052260c8b915510f6626083d8838b21740e24b55853e21b253cca790ae5294e1218a52906b20d47d947c587c21f12587c18f0321294e0a784009247100c2b948c18b16303c2b446f58c66162a24bce11044904be69a8d33025e04a424b8a528dbb2d9458f86f48ccb02cc36e8a268a73128c02e44dd8cca2d9212ec8bb1e363cc412e42f389ba2dc2140cedd0c11078e4ea8539050104de179813703c516fe14085bf0a7227523fdc4030d991dee2018922827b2d945b78b150dee0bec3f980d5020604f2272c7510ff6139239fc3c9142d156e055841084db09b4587416d850a1dec157413d8ab605b409e8198879b1cfc460425790ea000c12b42318a560f3210fc231043d2d4e2b78c3107ad2d465b3883f0c661dd25a7c53315d61432371cb6510b61e1c371446b96c616bc4ed855f0dca11ac2f14b4d8a3a14325a5c1dd08e9294e5298d348ffb22ac4ed87fc92c717044b1820c8abf217c38f86930bc6157a5a4c68b09512d1e05a86e488cb02cc2324b459e5a097a0dec1bd098d097648a825c968720ec33b4b41816a0ee2577c85f15dd086e4988ec6834f086c0d382c88dc72d9437587e90dc51be64b786f88e5f1a4c397432796260a641934b3f8aae0ee259ec6610cd2156a57cc5e915f120de57388368413131c1044147830a051a481c693167a064a3a5c5a712061d2a59ec5ad10b6070a323c6470c8a2254334888f10d9289e3c387010f7d245e4e7891684ab2dbc5898a26845308a412a4ad796de1bdc56b4b3b96ce1e4c41f87b096731bb42d0477596ce1e1c42d854a839f3a9c5b48acf15ca3b3c76881cf0b8906b659a88c9118e2c02025c1ad00951b2636481988dc70dcc60486e28ee71dcc3ba8b7e966f30c43fb45898bd617ec2c44b2f86522fcc193446388da118c2824b2997e6141a593c83f0fc12c9607b8528964717e434e4b199dba22ea588c35f161f0f0450b4b0d85120a6a193c35f064d2c167c98fa71f7e13241c38229160a095217acb630b5e219c17a4b099f263e9c7df84c9070e08c410f8b05956e0df41838fb895c30cac570483793e220da56bcb6f163e22ac4af45419bba37942a08ad695c3197c44a4a979e3a3cc21adcfb906b528d61fe851d116928c65b2853f03ba22d410282368503377425689d50fb6207a0fac1f50501161629088b4869f25bc2c243498f2e0d3c1a44a2f96ca155c0af8236803f007c049806485032d9415e8280943f02f405588988ac718ac2b149e787fa1c1a272c4e51b691e864f38fb8882736d42098db68dab1b742bd45f381521e8436a424d8be60932089c113049917de2f985f68603044c2fb4231860208c2114c301045118265178608936f28bc78348bb945e3c12103c207146902de05b8a34844b38b411248af9b8228c2141c3ff05051c4e0da8a1e87ef10241fb463795c22d9a28cca9716cd0596483816484b318cc12c44cf915e2da2265c63716e1007600f801d099502c62678518805f02c40174335866a2dba367c7130d9d1b063608b6690ab21545b145c3936e22ea270c5c309c122065b2879b0c02216c17c411d96c60474440497590a625d237ac6f5110502be03f80ae8247048c0884a4386be0f141d7495192a23ed2441cb650c06220a51cc51d0a0d0bae17582d4893f127c5218a389413020c21b408f90ba159a03dc08f00f515c64e2857084c73fcc131481f903e138224cc3c9138d05fe0bf8a08892f126424b81949547211c41d8358906b29747da423b90b61e1c41a404f89aa013c11d4a7f963629fa021c0430639298e70885c0882f3ecc7da8a631f6a0e0c3588a5d082d26de55189b684c73c74131434986921082131cf31122a09841318b0391c2) (q (ReplayFast.packedGroup 6 0x2dac4848822878700541e143e983d62b141e1c2dd11fd0a5606288910af1020e5b5808307d106ce2968295078606ca354cb670c661aa2600c4050d9921f6319887c97fb252460b88fc8fe31514589837a8d6b34d469981290d6a209a124c7f104922d925fdc36d1212141a5a6cb7108062d325fcc40f05d52fde171819488772d9429f843a87130f4c1c4469d8b5e1a724e3c3c9138d2fd634584aa97e3368c2a9899897df1d9c5694bed82e2042438e494b96de252c21e49b989a2135c5be495f82c615144af4565937215925bfc9bd0e4506ee5bf81ba92c3165c405488791562a2c4b0464996da22ac443436796d60d9c32446af878a1aba302c51d07fa142a2fec5fd0c0a27b4763412182422d8a5f5c9db16d9275e4eb88a713c6239a33aca8b0ce914a61118528894f129c2c34be98c061a764ed869c97cf0ba42c344af96e213142574665907e17b457d8664894f0ba42534be58c6626425f1c1dd16c923e647c8aa8977f2c445b448bf920a22fa56ac1290a9a2b5426349999b562b42368c0a1014a02a43d286d091e31024207859490af215c5b348c99626242456c475f85e6136c38a875e9173195c4c247fd977e2da23f2cb6710be0ea210ec21d08410e3e201848b09760e3a1cbcb6b120a0e72093c9cf114a15b2056c127072e02b233ec54d13dd157e4de85ed0cf9138e5b884e311710f365b189d310be1ff41e685af1192231c2ff855f1686064a3a3cbdb0e2111a623486588b432dbc17984e30b42228c349874681af035c47842d396c6217430182d28563180c4e982b08e03066438085fb0fc916de5b2885d0c0616da48ec91d13311ee642e87b885d714fc1bd42d985b20baa07fc4df01fd2bf61ff81e48a7b17a457e40ff8a7a03fa1c4cb6b011214841c4473b8dbe1cea5f0c85f08c91b863708b6297bb2dbc59c86ed174a114a57ec69f12de2bf25edc545162e142a58dc0c10172030c5b68b1f07692a1e484890d1471247e48f8b7094af146c10582e714ae115253dc2f3178123064558b1b150e1672364c1390d91089e38c838a81c310a411380e10331187630e88c08dfb1bf453d443385ba10ca5ecc8c7059907165b189db03892f5e5628419067516ee2dd81030a45269e2a28b13134d18e61af863892472dc425d892297ab1db42cf87608b47168c3b6827c83ab24240ea8b6a9673299c59c45898e020a142c4819892cf17ec4b7896697a72dbc58f88ab0b412f4625d8b708b67064c45285b2979b2dc420d840696a72d4c5b64bcb87da000c0dd4bc996da0a1444f890507292f1e2a28b1706f50be65b282f90bf62c7c37b875901aa066433088a314991c5e2998ae70f6a0d7c5b544d58b5a232431887170b2e032a11ac23509a92cde19c83370219244e5b685fb12de2c5c4848b3712252ca65948508978b058c0b0852297731ac41494b9b90b60ea25b9c545163e0b145b247238b7a041c39144af96e2136c20784ae96ab265c1cc4b438b5e2a2c1554b218b3619ea244c97f17be12222a2c54516de2c845b649df927e0ba418c495196d602ac05e8285121215fa103c2071b6a02dc0e48d91178e36da38dc9df16d50e3e38d838e841b25441064b2781422e6a323c9050c8d20be0ee882e8b87170c5b14443881e2ee2115c22b0885260e2ba8982888308ac2204b0996e62d9a332c0c30cc9233e0538b548abf157c5b148cd919a233a57cc84316cd0ece4e783b2852f189414b46f58dea2d9a0e2c1c516c52bb65938b66917322e45b84a7f95f22daa50fca8914fd23065848aec909b030450f437b86f6141213fc71f04fd1a3e0f0868e8ae321342b841db91822d9a057c1db015d158e48585628c5b242c31641bb83763c8a0dfc163037e1d82351c6a316851e563ca8b66978719840cc88a30b290c7e16d831f0cb12f065b8838b178215ca5dfc4bb00652ef64218bb087130e245b548d99086235214cc1df05322ae428246e796ce26bc46388c911b20bf437348d996e2100c46c8b650756147428648d996ce26bc0da88d90e2a2d9a46cc84311b12dfe0d183ec95ef1b6c0f24af195e22bdc5bf4bbb8e3a07f2373cb670e2a1bd213ac2750b011b4637386d10e5d0b7e29782df0865170e1f085c28767128c4ed8435076508461228210977314fc5a541bb9e4a0e7c0dd455d96c6117c0cc85f90ab919065b582e70c810e2616d838885970fec24182ca8423021c1084bb7898a21225dacb6b0a420d7c1c442a796ca07741534bb390861c544034bb18e2a24ea4ddc9bb16c92ebe5b8818f08360f7a5d6cb710976100c2034927924e06420bacb6d139e2c4c455891b0e8105ae0b5817511d12eae1ff84a8897312e45b64ba98aa62b425d3c71909512b1e6d18d910aa62b1a08fc4d109ae047a2dfc145027e07921f3c84b14c106f62df81bd13a9075e1f385cf03ae14dc77c4ba596de2a2c4af427f8f4a09fa176c8ab16260a142c042d785ae0bb25d1c19505c60aca5b0cb670f261882220c44315510e565b689cf07290d4e55b8aed0bc22d841be434b9122045a166c9cf0599043e79788e0805b11045b64027805a009c087404389f6010a1a4c243048a0d241a58353032910f614f8193056e10f23e6cb6b12221f320a4c4bd02912ba6574862915b12e8602c844890a32ba442846d78f26064c31486d70e5d214648d8850973b) (ReplayFast.packedGroup 6 0x2d42628bcd05150cb6005832d1bd2177c1808e1c86df03dc2eb432d9bba2d9c70e8301065a0dbc3c3839301ee347c42e8625125d0e4e2eb8bf113810e3e05b82070392368c2718d9086df37cc5b2800b077617ba196c00b1bd6177a187cb6b06be0f4a13fcb6d115609d2133c90916d900ae015819484bb1c7c42f8b4283c726e42b941d5895a078a09fc361141103364b7810116a501ee2628bf480131c54315862f053e00245b68c070a3a1bcc5b487a516e2248c1798859071e1f0a027ca8b11f9002609f8b6b009e2b9c317862b0326223c5b6890916d200045b888ab0c4a2d8c3198c07036a100c48f800913261a2c5c98a4703d6128c212808d0529013e315862f053e2db40c98b6900022dc4455862516c618cc60381b50806248c48f851d0012264c345874f172607ac03d845d065a013a004c0cd0c5618bc14f813f16d600245b689091d4e342411185d7016e002c5b486331382368c6d58ba91bd6177c0ea8ddd0ece17dc6f2851d16e2100c29b8ef71f8a22ac75d862516c63ce46068f0d180e2b1c2a0822504ce033468482230bae02dc315862f053e04fc5b58b6d1212064c5b486331382368c6d58ba91bd607546ee8767158e15041128ea70016177c2fb8de512460bcc3128b63180e06d427e850304ca0ec44e683c704fe38743128b630c6606d45b88b6914923a9c5b6813f16d6242429b8ef71f8a002475d862b0c5e0a7c79c8c0d1e1a301c406881110b6214c4308ad916ca37cc5718add07761b1412e84d108e2135c3cb886a84ff0ae44a481f9109a2a3c0cc42679726128c137832d04ea191c4b6880d1022216c42988611c3a2b641e78b651be62b8c3da83bb0d8a0972132cb6d121222ac251826f065a0174323809703c2216c0ffcb97046621620eac62b0c5e0a7c09f8b6b16da24245b4863312460bcc4e088ab180e06d443c8aeb0bda20444a481f9050a071c2518274827f18cc0da835f03fe2da2086c6f310b1016e5408a5d04a901460688670809f21c42ca40098e2a18cc3128b6307c218ac3178c0d16da301c0da813f04b20dbc1d8871309fe13f427c89590a0600242d8805100ae2e1402d8393033e064c14f8b6b02962b9c5b688a907aa2dc44398a7f05722db40f0885b009e00144b5888900c9013e5b881990e3a1ccc1ff8267175615cc22881bf110a013c438405b8c5e18ac3128b630c661c4c4ac800900ae2e140cf819300b616c427c81b507c20ec41ea825916d62db41b7884d16e2052c43987e312d61c7413e880d102210e2034c265061e01a204cc4bb128221fa004cc0716da18ac317825916e218cc3128b6307c206d41b783b10e260434088827f09fa140c04c84d909a62dc4004829f16d20f1c3cb84b310b60752259c23702c621621c9cb7113261fea12ec81d0bfa0dfc3058ec71dba097215ccaab154a22f213fc92316d107565c38b7107aa1e7445e8aa5109a07544918b68821b2db4315862f053e301c5b2810d03c22dc45c382b90bf607544918b68821b06d43128b6307c2043404b82b883ab1bdc17984d90f0504fe5b8862b0c5e0a7c6068b6d180e100c38984f912b20dac09f86ed14aa18ec0ea8a79176104fe1c98a67027e09fc0c984b3097a054422844b391521bb42df83ff04ce132c2c743938dda0a7c31d892316d10aae40580d104f9075625e868b096506b6379839280130b04004416583ba294a067ca23106503365458b71019a12ec5b440cd96d206d45b881590792033c0b28b6d055606b420184070ae61a440668b6b0a360d7c1738ba082b3128c4d1881e819b2db44558c07036a09d42b6874112d6025c076864703c2303c4068811166e239c0668193053e10e4496886c819f06d45b68b7111560aac0d68403180e033c2e0870b16d62da41e4881f075e128c27e850304ea15b43a0896b012e03b40c984070ae61a4432381e110b62e5c119815882cb06d45b681ad02ca20845b44165836a2db40d681d5036a2db40d6851b16d20f24410816516d60d7c04484f083ab2dac0b28b68835b246c0ea416593e20aac5b688ab180e06d40d68165103e128c2b680ed10d120861558b7108062db44558c07036a170440f870b175a1a442518b6b04ea1d044b58647101a20444a7481f87920ec2245c6ed020b035c08242ab980e2db44fe87a50556207c5b880a9014a100c5458b270de6054c10087c30916287422884bb16d10aae4fe8b6d1156301c0da8b351042204456082ab13822da2155ca8b0de60aac3e187630b4e051421184a307620f245b448698bc6064c5b180cf019a271c4734647951625240fc819881fb2db44848199050a254407e83d6835b06b4323434b96d22dac173835f174107be0f784a3069510362068868903f14cc28d88c916d5078e0f1881e80ff00540068ac500fd0d4e7c48f910f5613241c38353043d302e245845298132a2c4814c0796262db2602c1dd0ea9300e5b3869315d92d0620385730d220bcc06a408f96c6178c04748cf81520b844674ae5836a0bda47fc63f0fc920ce020803f0e611bf62b48c110a951b865b185a910be1b821edc2af0fea0a1206bc0d711cd0cb62518b6d065a22ac17083da807320cc567402b805600e408846d383261b4c37e48918a42208e207850e8b8b2b3c57289ed0b8919061e48b4087a72dac1e9864087132dac1c48ac48a5b))) (q (q (ReplayFast.packedGroup 6 0x4e45b185af0852038424a834102d111de5b38793125d0e3e5b7847717e611ea090cb630b5e0e3c09040c7818e2d9a390c98d16d1182614086010c111c3e05d882c80770f2401d468196321ed4300c9ed1d8504765b183e1023905260c88405029117fe5b484bb16d20cf4171831c8aa3217c38a85508beb154c55f434982a61b7c28d89dc814b029405387a71611074e0e9834916d108761228431043916b61fd844e8b0b2cf45b744938f3a1ec2111c22315a222bc4a18528820f2db430181068627124c18945838f0e21022bcc5450a7e16722a7c009131d11ce0cc8661145100ee01d867e88772bd44c5871f069f0eec42c431391c22f2c796423396c6347435381b8844f2db42fc834e81ef03dc1f58d1e82db1b445fe40fb9d76154c41384e1152903c65b58afb0afd03b65b884db175d031e42183a8813f25b43b9816c80f31c84577404f8812027c0ce804f00f20da44108b6880f310244f8804f178211b419d404f96ce2dc406384db08e211b4027809f01f601e44f88097146e102438a833b06be2dac5b6802d0c0217d4440896b046a078432340c7809e027c07d807916e228f451b8a330812089c53c80c706be2d545b58b6d16ce17d44e788fd177a1ba2063c04f013e27c42048b6d0c022d9429f833a813f01e45b88a3b14661024334809f09b22bcc5b6409f9782027c5d68b68813f19a404f89f1081227d44f980c718122d9a063cb650a7e0cea04fcb71081229e41138079147628f451b8a3311860d7c5aa8b6b16da2f5404f89cf00f1027e3a089370e1e031c20f407996e227c451e8a3313e610245b3809f16ca14fc07686690d0203c40768b6713e61a04334819b013e2d940278097147a28cc03c823306d20a24321843b03c216b43ad4233813e2d944f8853f08120cea078cb6315de2d5419d40ed809e0c4c4f8809f16ca14fc204833b033a10241b480ed10422da2076c09f009e2d945b68b7116aa0d7c5b583690bea03ec07680f116ce025c51e8a371466102438a81dd1086153c1d481e1087608cc1448557071629e4011893b0d1e128c49b431396c617fc5b6409f809e0c4c5b3804f13ea27cc04f858316c601e460443138cd218045b6407983362d9c5b889f1009e025c4fa89f308122d541cc8407142e063c1ea833b08e60c4c16a89270aae2b1403c8579011a12fe40c8843097d0c4e1898b688b07180c5b6454f8eda1e2c40545398a9e1c72291cb6d050a160a231c6d3101d092e154824b012608e20d8c1b112fa25e40cc43d796ce1c8428c40cb8a7e0774448404f96ce032c5b5804f16c628ec51b8beb00b9041e5b689db00b9032e0278b6313e228f451b8409165e16145b681df1105013e231886b08c60f5c1b48a1707aa005c008804f081215cc1ff8bc1044e2d9c51d8a3713ea2db402e84a30a3e2e4c42180dd01962dc44f88a3d146e102436d81e5028616d429f8bd71619032e1428b5304e6165c08385911196234c06543d796e2118c02784090ae60ffc5e0838b044e2d9c51d8a3d146e27d45198c430a7223f4291819b16da01744e5827313b20f5c142896d0ed2107c49d894d11a606a2291c9f3146628dc51e8b67147627c45b884630812013c1c585390a4615cc1ff8bc1044e20bc5de886890d72dac5888b688a7314e42ba8997018a0eb2434cb6d161a08840c783d711fa0a12291cb650bee148a231cb6713e228dc2318b6d0c92230c4828b6b0a422ca227bc5291575118e51b8a3d03be0774291404f96ce27c40278b6d08da28f451b840908c613dc1b4882f033619a445a888088c7102419d404f88122dc426d8b670e2a27c4231846d06f62dac1b68471147628f451b8c4316da0f5c4b7896b0e3a191c027882b050a1b6c124857a905f077c321882e90b337c455d482190422dc2417cb670a472d9442d8522904313145a4444d88a22f7c226481d96ce0024406c79d03991fee5b28df3077637ec24b44c19d4e2da458c87b506ae3b0c2a9824f1d5e2afc26040f781ee2b444578943164917761b78bf0830317740c041138a621b4c2ef880f0225168626c85a08fb7100c04c8b6881fb03f45b547b59dbe22ea3cdcedf136d182676f86088f133b744db45fd926217f23c1c9311d911d3e40e85fc844b384c112471f9c262aa2103c2071bd11bce1038dea8017081c00540b7816e37a2369c0b71bd514c605b800a8447088c29845d78446175a07bc0f70a611b461ff82f30ae50b4e1698b6c863f0c7c5b4407b80f62dc2364c9e3177d01a618580688d8b1e24369467198022dc231dc0a913ad17de3cd8799120516ce4f185b2845727fc5b3420d845608322f7cb35124903360668b6c821b27f4086405b80b62dba2e0c8ff16cd16fe3fd8b70824f246409342b185622db2061c0c31791150659c8b6e89e321645b743fd87fa20ba09fc0c5027d12ce05188ce878700441e144af93f21b42256c8c116dd10e65b689d3123900c60648030871f10a4364432d8c4a347a181c30316d905fe753817e8303177c0c0411395a6044a0c0cbef022505fe19680b7040e07242eb8da31b2203dc68f8d1d1c3a0e3c180817f16ce210c38a885f0c4a152c2d7817716e206042578b6f151610e43cc879b13ae236a21cca8b16ce217c2d78b651be60eec5b685ef0fb6177446389ff1bb90e4e5b28df3077617ba0bfcb7102fe) (ReplayFast.packedGroup 6 0x11842b940fd82ba2b9c230857281f715d454e8843118a204c42d85ef07d62a945588bfd15ca2d8c5b68913114a066444580fc81f300040f5891f16ce1c6425d8575108603e428181df0e32099c1e78ac516ce1ec45588025153a29c41d640f990262ff2032c05b16de103c5b28923123e01940ee8b650a7e12ec2078639180a2dac133871916ca103c27c899316da2d9c1f5884316c603e438b888f176621dc3f1896f050a1c745d886db0e7229d453b8901173a057432682f681f3134426b8b650a7e103c229845b145608da07bc8c7137a18cc48b40a98a522aec4ea8ebb152a1ad4116406584ea3c341738b6b16da14dc77b805b16de103c48f8e1d132636440e489c10aa603dc2318ad302262d9403283bb1be637746f28dfb131617f41bf860b1d76086c5b3850304ce0ba438c8da31f8a0c1c7cf884307d6347c5928abb13aa3ac476187b500723c6c7808f311e2e3cb412f82610c2e03e405180a701521ec456485b281f33ce447083471f563ef458284c90b9e0e1c2e58229156e0df40f38f911f121c5c3118bb310ee1f8c753896f050a2a545d88ed114ea29dc5ce88cc80cb016c5b7840f123e09d44e08b6705ce2dac5b6850304ce0ba438c892305e62d9429f84bb15d620f43c982c716c608746f989c100b62dbc207891f04ea264c2a98d9101ee368c49182f30e320b9c5b58b67107a0b1c68f8b25157e37ec5b187931c3a07242318ad302262db429b8f0d0a06099c77b82e91f8a2d9429f83071f3e3aec05180a701520094011806515622ad431088630b66078479c8ea70e9e26cc1bf860b01f202f40d183bb059a262c69981171d5e024c76187210f6a2b3c78d8f011e623c5c48a8f2d04c2238430b83471f562c142e785cb01f622e468440f996d614dc77b8d910392044c2318ad31d4e1d3c1bf860b1d7626cc6f98553164a2afc6fd8aeb16ca2dbc1838f9f09823c6c798891504c2185c1dd815b13160d5c7578ec3159e3c0478b8f2d11c20d1c7d58fbd09920e1c1148ab706fa079c7c88f8901f21f8a032c05b16de103c48f8023004a270449182f30e320b9c5b5827516ce20f41638b6316da2294281826705c60ba45b2853f05fe07840f782cd16d62bac3e6898501fa2734001806485ff2d9c3c9883d16d62bac4a48621166a03f43b486d903fa04ec2f687be843b0a240318237043a1b6412487a2843b17b43f18279050a1b7c001821c81f32ecc142406581f20192166c793107a2dac57582670db217b44c28279139a03e413840fd96da2dac07e828504de0e741ea83b0858f2d9c133885f027203844a48a6e84eb016c5b7840f16ca14fc602426596ce1e4c576405b80b627045b441db96d22dac28d83c1069505ae4e0805a82bb0f541e0842482af3ac427540e195622ae40ed405b96d20fac5b18b6700b61c540ab8b3502ba016c1f58b630146029c0548157087a147417488c7081e2d9c38a8a8b13f6110c5b5865f11162db40ba80e10c8e2c4c16687530f8505765b2885b1039055e5888b6b04ce055c2078b670e2a0024453884305ee078442d815d16da2c4c5b58bb3111e2b9c43b80fd0fc602f452a86db0146029c05487ef12d629dc53a83ff080e191c5ce8b6682bb2db45898b650a86077429f8b1116d6103c38a89fb0002028c054851d12461344238845d04ca07b411b844d048e052c52f415782ae028c05380a9087a0ba4207800113ce197c5b583c106ce20820abc40f16ce00040ab81eb1041055e5888b6b081e1c544fd8001014602a421f88211782155c1b5846d16da0eb4589826481c32f44605405b81c2100c54589fb114e2d9c004827516da248458984f10dda016c0ab8167020a128c5b4851d05d22db4490800116221c545b5888f10e61c1c0a9814b0aae210c1d88219033203341e8405b914e27ec545816b16ca100c070815d07762db427886ed04aa24847868e1d0682347c1b785dd0da6203c56982751e72044c6848b67001237cc75d80a7015212cc3648fc51d4e2dac77b87150e9e26cc29b837f0c16016c05380a90d922dac5b4892116ce00043c9883f13220b1c575854b16560dac3f18b9d10420a140be873280b737746f28dfb13163abc76187b51e363cc448a826110863aec70e85dd1bca37ec4c58eaf1d862dac29b8ef709e21bb45898b6700123e746d182f70e7a36dc17f885310c22dac27886ed151609545528b2b0fc60a144b48b9d06b2016c0be89c90e650bfe2c58aab0fc6267c14284c712ca06e45678abb1e02275478b8a9505fd10a625e8a0085ff3cb42e588e10b9e0d1c7d5861c858f029c05481570d92285c1ea898484eb229c4fd80a301520adc4638a8b16da2c4c27889cf091505ae58a82fe82bb03840ae84a302d6273c5b6416b816a207c5b4415d96ce002454588a702ba169c0b589fb0ea613c45b6416b82d62b0456587dd0e9207320b5c9fb114e0b1a0aec0e1151627ec45380a70152239c4748b6913c60574364873f0e2a2dac5b68275060613c44b7816b012e058c37b848d03c20fca163ca8b16da09d418184f104aa1bb4163434196ce038454588a7014e02a42d7885f0682276c5b64341949623a40ae86c90e2a2dac09c872716da2c4c53740e196c603844ed8b6c81c32a2c5b185af114e100c4fd88e916d2247c38c8b630b5e2a2c5b3800910be0bdc343865d108a)) (q (ReplayFast.packedGroup 6 0x10145b4839b029609b2043cb6b16d2021c5b88b6710860b9c25d840d09ce18cc201862316ca2bfc011877a815b238c087839f0b92172a041cb6b06c2020a043cb6916ce210c3d88b6b09cd00760d984bd003a051c16f81510a5e04fc345819100622e3c2108093010e084414780ad05950ac635f83e283af275435988750562347a0ddcf89021e3e4432c83530b9e0fb40dd84510a9a075a359cddd13aa19f40ea44e59be237ec5b2898b09ca10ea358c5d717e11a86379880e8d2f1de4567463d920a18f2347c8e30d1b173c1a686818c362c121adc9e51f7a132430688e30c223e441a38fa706b518f658f868c8397072c111450189da175434040759f3e2dbc786843d0e5624541308f011e2e18f2035cb6f02c214fc280807500d51a3645589cf12cd0d9e1b38724892723d4249460991ea182231ec8e3069a0c1c30b863c870f3e241c346878082298208ecb63016a04720e5c1cb13311a0e288821e8d031444114467b9e2e006c55943879f220e1a1f4c60b0e5618441f4463d8c3e3ef411484c90a210e1e7c4863d0f5613242888229070e19ce30d864d060e3e72338cf910c791976753874e8c3322943d942519e5a09421a3c3470c3119661a38fac8c9b226c30c463d91363eb231dcf1d1e65183e78d860e8bbf3c6c79945318a62177a005c00b0bbd187e7f9861e8bab3fcc2ea45119fe61442245c68d0915152e055854a813f25a404f463980261c3a311cb9b16cd03e607c8b708c4312f45b8421d843a2daa052c0a516cd029e053863a8c3b2d545b8435d86ba1962300c6fd16cd08d611a8b648497092c5b245838fbe2dc2261c58316cd04360868b6e8367130c0d94127824e2db2061c0b9018517d638c86968b6720fc3c787e08b5b217431285348ad715ac5b845a586fe18322b5c4030cce2da2198c3311805153e548856a8a97030451341f596ca05840fa45358b4a1a845f4449b9d76347c24d80a889af26f443e42ff97721acc17f44cf96d20b9c26744cd91d230dc476439380160e4a260c4b3159d12fe449847e89671ad4270449b952a1144127835689271e24300879a891b34d435d8d328917285c34183d511b9121e28e8461174500fe01f84cd05ba2a4a23dceb11d8600e2230c51d12fd114670482491c0d006e05580b30ef1006600c801b0e4110f675383a087132dac0f4826907110fa648a8ff30e050f461428b52879f0a241fe43438b8a3c02172cdf305ca2d9201dcb69068600ea1dac793166a21420d8c7f9036104ae55f87fa80db04ac036437d8e260df21d1c3c1167d0e86757824287232d9475389b30d020b34757437d971619ca1b7c3e914710d9e78b898883b7100c5b484bb03b50b9655f82e4829b2afc57a40d396de1d040a640d181a6034214ccb930b15090e3c1868082db2dc4207848682d72dc420187bc82932da4173863d02910346068867a829f2adc7e2837c82132dac0848b80803f2d9400c801e81df2edc5b440eb9d4e154c11640a181d603bc2a44067886216b2026c0a1014612fa015cda30bba06e42fa40258eda14d2011cb69097605b42018b67004a008c010851d06ce0dbc5b281dd17120e440f0885f00562cd45cc850b0a8a0e8c5b2867f00ee013400d814f08a2019c4dd80970c9100ae5b3839110be07841b78b650a3a2da425d816d08060094011802103361c640b5867f063201dc1748b6d00560d9c1b78b6508062da425d839116ce217c010816b00ee2d8c0f08b8903ba14740b6801b0486053c2288067046e26ec2a280970c9100ae01583a70a1a0ff454580a5129501361d3802b809a00aa0b5cb670722217c1b3836f16ca2e240b68025004600840cd87190dea2d8c0f0851d16d2100c1d183a116da143414c868f009a0bf40b587db054a0ba44ce84b28723100c1b3836f16ca077428e816d032e1c645c48b6909762d9c1da8b350ae6142c179854507210ed64cd8b66872307e45b68949050a00b21b7cb670e32065c42d816d06ce266c5b3885b0a3a2da425d8403166a30442b98b4105e622dc1b78b6710b6077c063436f8a1628e42a28b6d06da0a14016436796d212ec20181da86972d946f983bb09350d062a78b6685ff1ac446b86b905250b966fd82cd8776262a0b6c2cd080605b43cf8b670c66077c063885b151a2d920b6cb6d139e2d9c0c58843059a2dbc20181970e322dac482816d16ce18cc0ef80c710b607745b2416d862e18145b28545153a1c440b68732859b2dbc2018b67004a008c0cd8719166a210c31983f109261ec41f5899b014a064c5b28ab916c614fc6028b6d024e0e9c34742c78a6e3c3c78b429592fe0b9213ac5a30769097e5b3863f0a3108760448828830b2dc4009800f030a19c20e3c1e110b608e208bc3ab1e7103f64df81c681f706d41d440f9897a03e202cc05916d103e60c587de81ef264c3ef408b8e2a2a72032c7ab0e49016602d8b6f00ca01645b3871505ce2dac13382e90976103c42d82b9138212c43f188b717fa223202cc05b16de03dc5b5851b06be0f041c880590976103c19087fd011610c40ca814f08a903de03280f701f217bc5b340f996222d8c1f540f796ce016c5b7840f123e1c641338065097600043ce80fb00ca016c5b7840f01f2099c25d800100260dac3aa854516da229407b810716c6285c2ab83ad09460a5404680fd111e) (ReplayFast.packedGroup 6 0x103c2a18b6d016213145e08583096213444c9818b142e208c1de8515047e26e404b809503da2d4c410816308de027c16b8761124e06542d8831506160744036403184ce214c4308b6f15162c4c4a782551656293c1ac82af0102272c250401d96ce217c68f81e11a12175c6ee80b70d621d9c2988de50ff6093432e8df31bf62d941dd8fc516e2020c75d8da31f120a6459a8f391c3a262c10d8609003a0c1c5b68f0d0a6e182c30880ef0e56245432681dd088614fc018801f02b63bdc6c887210aa614a41a58eb11d862b3c7808f1711c63e4432c8fbd0e4a3ee42f085cf026a172a077cebb1bba1ac46f285d7016e1d9c3fd8df31bf62d941dd898b0436368c0774135826a084200ecb6705322cd4408880516560074429886103c2020c5b78a8b16da24242788b13115609540b186ed08460a1425189cb16a60f8c04b8199046a17a4066867707aa0edc27e42ff88f63c0216fc38305fe0a4c2f489c30ced0a6600e8b6703c234242eb8ddd016e1ac43b385311bca1fec126865d1be637ec5b283bb16e2020c6d18b6d1e1a14dc14c84431dee0dfc0188d910aa6210c2948abb14c610f40cf4031897a00c20cfc72b1c3a2d9c5b884431dee01641838f8910be347c6108fc51b4634242c587b10012206479c8f9f033e24541e7835b01f23c5c6c88f010aa607545b440ef887a124c77b80ef05be11ea14ccb6d121230840f08b6f09e22a2c58988ab02c61bb412a8285084600b45a984a3012e0fcc4218298826b019c5b4401d96ce217c68f8853184221840f08d090bae377405b86b10ece14c46f287fb049a19746f98dfb16ca0eec5b880831d76368c00d848d0ee206e42b28a630436182400e8b351656201470e834b1d623b0c567849316da3c3429b860f0e5604d40ee851d0a7e007c1fd41359e7224547c486110a6e3f145b78f9d0842279430b8fbd0e4a3ee47d38f9111c63c5c7808ef716222da200ecebb1bba34243588de50bae02dc3b387fb16ca0eec6f98dfb16ce217c68f848d0aca298c10d8531049a19743048da303721dc400d8f8918423f145b880831c3a0d2c7588ec3159e124c09a8a8b16de3e7c1838b6d1e1a14dc39586f51e7224541ad801d1e2d0fee1fd8003171e10c4399821907fe2d72210c83505fe0a4c15789c3084100767808f031dee00742e3413596ce30840f08b7116da112442188fd026a18840184135843204d458480588893043402c8b08884323ec4e581a48103099c0f08b6d04022e742478b5280632d940a383fb03ba2724500853f07fa11841e78081003e264c0188194803b00746c8437b86f63f140a4441396da2b9c5b78a8b13e222ac589837b14d6034a1bdc77d151627c4376837a880b2a2c3ae439f92c2064a1bdc8ab1626205c52641e383c613920e7cd1f1bba2b3c0e78019003627ba0f1c1b91316123433e41d589760fec75d8ddd08f6075469a8d3300ce04cc09884890a4a14ac0f143639a3e3aec6ee8d09052a3b0c7538eae80cf12ec094854d17ee019a182c1290a9a121a032cf9d1f122db478685370c1e019214acebb08f62b3c35a81d4837b34242948df11bba2aec5b28ebb015211443a88779152a05d60de80b90d6503be1fd852f0a5206e46c881290a9a12f414a40e5887a0fa2041cb7102ea2d9c0418b6b01ca0c1429080ee860b2dbc5b6826b96c6217c31282f508ca0d844558b650cc2077419388f1065103be1fc8b6d05ea2d92072c08301ca03bc0ee8b6515ae2db2077c08301ca2d9c5b5817516d22c44290835f16de2db445589cf110e2a2c28485070a8a10245d28a1504d622c40698105176625744f180ef033a00dc49440e596ce2dac5b48b110c6603940ef81dd16ca216c06340e596d605d45b48b1116ce0392093c7150d51039620785210a0e0bac1bd836316ca151442d8b6d139e18cc38a81770116031c47588db114a049c18287410f961f4c072417582ea2dc2165c62510be0d820bacb6701060b2c1cf8b6d16de27c454589cf1236095450a888711562c4c59a89ab151605d421181050b4e231c26682fd092a2a8c3d8439f873e2d945b58442873f2d9c2f782ca839f3aec75386b11bca37ec4c58eaf1d86368c56781cf0d6a06e21b0c5f90d3e1a7214fcda31a1214a46f98b651c3a37742a983eb0696126a087cebb1bba238c0878f231e4a0e7c2e5898112f6209c209829e86a73aec6ee847b05bf154c1a542cb96d60fac5b18b1116d10ade18481fc853f0d2c54a41d79b4634246c885290aa6377455d8b6d03ae02e40de8d1f0c4e219c29a426d8aa636446d18d091d4e02a20a4c14916dd0846753822c8367193430d84151f3d05267cf8680810f0c1c47740838106021c0ef8b6b06e22dc2041cb6903662dc45b582e70782020c0a441b3810e2d9c3d387a50422278c5b48b7102ee0bf415b81b313c61c544218b6b07f60e6c0a9821909760b9c29783c112021ce43b48321089206845b68199102618d20d9c4bb16d60b9c29783c106422db45b788a702ee0a7c54589cf03662c4c3a5842304a908465b58b6907d62d8c58841498a5e0f0416f8148803b150c00e40658b96184447185cf0c363e4428b806483672dbc58988ab1516100c5ee4087810e2d9c0d98b6b06be2dc40da89ad16ca216c06341b3810e2d9c0da8b6b10861f9431187b116c62d945b880c9027e))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac58f858f01aa3e747e282f51d76377468486b11bca175c05b87670a62368c0758d910aa6210c2948af50146093432e80ef043610ec70e40ef850a22ac58f8f0d080614dc7c480ef03be077430085bb1e722c443bc83831dee0432077c371150e3bdc51687f7005a0dfc3bc8f3901dd043614080ef96320fa2075c403097612a428e83c31042264c5ad40638e3e3872014cb71003a2d940ee8b6d010634241b88ef70bae377405b86b10ece14c46f287fb049a19741bf8b6508060c5c5b788ab15160b142a281dd150e14742868fc51e1a37cc6fd83bb097614dc7c48ebb1b460da41b584a91042364470e85530a52262c1a5843d1d623b0c0758f39022e273c0168649074e008c3a0896b012e0a24323840d00c6078442f82e3005226ea075c60b1f3a0fa41318fb31f6a3c042a0849e81533aec56989b3087a2c644c5845106ad007600e8b688147125c1a78224803b2d9c00e80a30116020c2f78b6d05ea1e744848b170152216c38a89130ef23c345888ef71e72368c6848d910a52154c68f85371d7637743588de50bae02dc3b38e1d018e0ae40c08ad308760024303821b0c1210f4305872b122a09840758f9f16de3f145b88f8903aa0c1c4f28f010c2e3ef41b340eb976621dc0cc40a396e2020c5b3801d0f3a2db4484856301462b5c2078bc105e613142c189930e2a2b9c17a885b117a2cd45888a1710ee0f54426808b17fa0662051cb71098a27241e1851d1246204c0b5868b0146264c0f58457104502a642d86250b5a180c4ed836101161cb2051cb6f021a1bdc60480a30585007600e8b6307d500765b48d091bba37cc5b283bb0152368c0758d910a5200741a98e1c803b2d9c041801d185a1e9c3d2826716da019c5888ef71e02020c5b3801d185a1e9c3d28ac915722db429b826700ce3ce47868f1711c634246ee8b711be62d941dd80a90d6237942eb80b70ece1fec5888ef7087a2a5c75d821b0a62093432e86090c1a245413080ef01d615c44218bb31b221c547538aab1f8a0a7c2e585cf1f2619640a4837b1516002402d89c305ee0bf4430885312c20d6439e87c281d72d9404f80ea81df2dc40418b6701d61c545b2853f1d76377468486b11bca175c05b87670ff637cc1dd801d0152086c298824d0cba18240ef8c2d0f4e1e9455c8b6d0a6e099c0338b111dee10f43068ea71e723f146d18f8900b21474183809f0c22154c4218f0d05fa20646c8872b0b2e14a448a85bd1c3a0fac14f88df0c9a03341a98d1f1e0617342e583fb104e06ea075c08316ce00746168ac915722db45b88b6f1516002402d88ab0b3a0bf407588430ae2165c2de841d13b2287a075c01d15722aac564899f16de020c5b38c2d0f4e1e945b684f10dda131c5b8805b05fa00247ce8ebb1a1237746f98b65077602a41338ea71d5e3b0c3588de50bae02dc3b387fb00ce2c4477b843d1e7214dc10d8531049a19743048fc51b463e24786872b0aa6210c2cb89150b7a279422f80cd1a3e1de40dc8acf1c3a3c041a58f17152a0192054c6b11bca37ec4c58e1c810336442a984f680cf18cc4de89b4803b2d9c00e8abd00ce27dc4fc87151611019e5b48b7101062d9c5b28f0d003a2db429b8abd03ba34242eb8ddd016e1ac43b385311bca1fec126865d1b461c5414b8d1f0aa6210c04084430a7e027c0ad8ef71b22019c1bf820d117a10f40cf408196ce2dc400e871516da2af402c810d161101b65d987151086282c5028a0d177a1cc4142859b10621f8a018c42105bd00760418b67003a02045b6853716ca0eec6ee8d090d6237946f98dfb00da154c6d18d910a522aec53185d7016e1d9c3fd8b6900622c4477b843d0e2a210c4128f0d0e5614c4126865d06fe182c79c891504c22ecc13384131f8a3aec70e80c707d60d2c0048d1f08f63e7c1368f010b9a172c347406d81062d9c00e80a900da2da2054cb67003a2dbc00480c680db2d9429f8b71081e150c0ee8267098a02c438a8bc10b0622f42688993166a2cc45958ab1142e208c1de8515047e26e45cf800700d902065b4808316e22d9c5b28b6d0a6e3c34201851d1f12007468485d71bba02dc35887670a6237943fd824d0cba37cc6fd83bb1f8a368c48f80a908860ff42448ef71326019c1bf8d910c1638742a98031018e0fac4c583631e72002468f843d1e0218447cf80eb0e563c5c2e5891511c6173c04040a996de0024063409f87fa2dc425e89930b0502064f28680806318cc59a8698803b34242eb8ddd016e1ac43b385311bca1fec126865d1be637ec5b283bb1f8a2dc40418b671d76368c0f0885f10c230844298d1f003a2b9c13381dd16da3c3429b8031088614fc77b837f0c16020459a8b2b15623ce470e898b087a1cac48a826116d201b46c88bb304da154c29485cb0696173c23d8f011e2e238c7c9865906f605244e18a8b11560d6452686ed091e0f42040c08316ce308400e8b6d16ca07740188ae716d23a9c4648f9f1e1a14fc0f0801f10be347c70e86f516ca077429f815b0e423aec6ee8d090d6237946f98dfb0776262c7578ec3159e020c29b8b7108863bdc2eb80b70ece1fec21e872b0a62093432e837f0c163f146d18f39122a09840408b650a7e2dc420784c50b06264c60240819b22154c29480a91e0617342e5810f0d1901b65b28b71028e077429f801f02b6) (q (ReplayFast.packedGroup 6 0x228c45489470e45018e5b88039003a00c42018ddd16d63bdc68f853b077614742868df300c6247c011892305e63f1470e8d09010227546c882c50a8a2e242a9828902960194226404596ca37c442d81270dee2d5c5968b330ae62db451c8a8717b63f1448f8b4105e614dc022831105be028a032cf891e1a2db429b8d090bae02dc358876715a606046f28dfb131617f41bf860b1d62090c395822f16de368c75384eb159e3c0478b8b45070e09442e5802d115608b44b58541098d018e0188b7108061474286804502d500e65b48b6b16e200c45b3803916ca216c5b685371bba34243588de51c3a154c6d180651b2214a421d85d7016e1d9c5698ef71a3e2d8c6f880631d62090c7868b6f0dee06042fe837f1e723e74201851d1f1212ec7e28b4107d20e0c45580ee80732da40188b7108060b142a28b6d16d60774543801d16ce1c545b784bb0072216c4918b4105e6070c0fc88e5128900e67c48f391dee34242eb8ddd016e1ac43b38e1d15a606046f285531b4601946c88529087617f41bf8b6b00622db429b8f0d0c160eec7ce8b6f1a3e37cc1a58eb104863f1413183e91e023ecc7da810f007101965b8803101d62da2018c031003a119c5b4403187d62dbc5b38843001200c455e8ac90ab100c65b3871516de00245b58b6d00622cd448480a507e2019a018cea71c3a377468486b11bca2d9c421871516de002417b885b1be637ec5b283bb13163abc5b88f0d1a3e2db45898b6b1212154c77b801d1b462da429d80311e2e3c045678a8b04aa13ac1a589d50372020469a81291392033443840319f8a3e247ce8f3916d62db429b8b7116ce210c38a8b6f00120bdc42d8b651e1a34242eb8ddd016e1ac43b38e1d15a63bdc6f28df31bf60eec4c583a10e5624544f288e31f221eac7d381810bfa0dfc30586110c36214c43084030a3a347c2a98da300ca1c947dc8fb31f6a12745328a67098e08b46c8842900622cac4e280c30ab1043e5328a670411011e0b985a0808b05440d784330d16011c022410d9f663ed4094854d154103de5b788a302d22942061cb6f16262dac4848aab133e0e1444c8a731719028e6ee8d090d6237946fd85d7016e06043b38ad31d4e1d3c1bf8f0d0c1600745b4853b01021c7c75783a10e5608bc30b861f045214442648fbd13ca2d1478b8f01159e075c27540819b460202041c2fd0de901d6684823280db131c11640639bba34242948abb02e900a65208198803b2d9c5b48d091bba1ac407b85531b4636442948de515ea2db4036808b010600a45d9871510862b5c17a885b003a2dc4207810d1be22aec03182850c6626f44e7890501862d5c38881470331018e5888ef700c6020c5b685371d76377468485d7016e1ac43b380f70aa6368c6c885291bca2bd4051821b0a62093432e8609003a00a4036885b05ea2b5c5d9871501162dc42078f0d0c1604340878fc51e7201d475381171d5e18941b08134828f2f1c51f41359d861a5a087cad7151622ac02786f7163e043c3e1890716f21982086cad703ba0bac08641179e1a2c4477b8d1f1e7214dc21e872b122a098470e8ebb1d5e3b0c7cf8d091bba06f414a8f030b9a238c1a6861b028d04361428ad703ba088430988770efa06644e189c50bf62d4c5858b1d0fae0ada07bc02916da01b417a885b003a020c6ee8d090d6237945b881351be237ec70e80f7022e262c68f8e090c4a16b443a80c7113e1f0408340f7821a2dc40148b6d00da2b5c00e80f712c50436041801d00522db40368b71026a131456b840f10b6077c0f581e9179e2e9c5e08583104222f4179818b021a216c31280c6821b04343ac840f1e7203dc4e78905135e1f643a28684821b043477b865504d211a2086cebb1f8a34242eb8ddd016e1ac43b38ad300522db40368083003a2dc456b840f03d62f0417984c5174e04d44108001021e14dc10d81810cba1824786860b1be204320a3c8e3010e3ef428081e71f26173c2e58553037904d656b840f03ba03dc14d41179bba34243588de51be237ec6d181e2821f2b5c42d804f0bee0be2086cebb1d4e3abc76185d71bba02dc358876715a6073c03a406d80da00745b88b650a7e0b1207bc4c501ed01b60418b6d003a00a45b28b71021a043c42189050c662dbc4de88ab1516045c5968b330b7201b208bc08316da00740148b6516e204340878843120a273c4de863316de22ac5458a1f0ae216e4036c2c50af2281c036410f96ca2dc400e8b4d132605aa086cb7116de2db4014801d021e020c5b685371e1a3aec6ee8d090d6237942eb80b70ece1fec6f98dfb16ca0eec2a98da3022e2dc45b2801d0219045e6c885291576298c10d8531049a1974304860b1e72007477b843d1f8a098c780847b13aa3872087cb1104d504360b58993169900a638a802916d103be58f8b7906da2fec28681df0b7500a66848ddd0d62020c00e8b6d16e200a478680ef1bca100c18b8df11bf603ac2a98da31b2214a455d808b10860bd428e885b097614dc4098bfd00c6043431989cf120a2d5c3a3410d9d7637742eb80b70d621d9c6f28403062e37c46fd8da30a52028c10d8531049a1974304860b060e3f147c48f391622184477b843d0e560fa448a8f9f070e19d44718d1f1e2e38740ea8f0081df020c00e8b6d16e200a442d8b6f0dee07f45458bd3028a) (ReplayFast.packedGroup 6 0x6f410f851103ce08147da878d06261dfa015cb6f16e2103c1198b65005614fc5a5402b80562d8c5b78b690486119c5b689db16e212ec0188b670c4a2dac207823316ca14fc42f85af0cce083438a881303be048413b82210f9109260f381eb0d05090e0158b6316da276c5b78b71081e08cc5b28b6b0c262da45b386250486217c38a82cb08ca077414d82210c3a0dac1b4887710420484368822c848700ac5b183ea846b3ce4581834c846700ac17a8b6c845b1c7457b819883eb3ee40fa421b8c2a12e410d4225817a030425c8029043724f41db42118cc6196c215420d80562d8c5b3871515d9005600880150815082600686388397175c0e586b0840b3efc34441f59f7e13b20f5cfbd0ba9079e7de868883c73e4c7d341bd9f8a187a0d7cfc50ba1067e55f8526827f04fc5b741478f0e051a033c067084d052658f8148821f1364087418996262dca01fc03f16d105b6126865c825b2b4c0c0865c805704b45b2802b16e2110c5b7412d96de2da4233812d00562da4588816d003a2cea0b6c02b16d22c440968b6f02da1c645b38b350d51058656d8b0715b104b60158b6f16e2103c0968b6503ba0baa09dcb71123e008c57f412d96ce00ac5b48b11108618cc42d871516de2d5c59741258496120a07cc905137d03965b58afb0eed01365b589bd120a18cc46a877c80572d9c026812510b634242eb86b10da614c46d18b6f16e2103c7e28ef716d63e7c5b48e1d16da3c3429b85630e2a00ac0928b710e2a2db4026885b16d6210c04580e50bda1e1c57d87750dbe2094317854b01f22dac1b68c3904e6291c378847f03fa224c38e40f990ee066438e85a7050606ba072c12516de2da4233801c80573e24018830708ce12ec3c3883f0eea2bb45a88305117a18bc68f8f390056149c569824d0cba0dfc07289230a3a2dc420783c3139210fc07c8457158a13ba072cd910aa6067c22080e4824b2dc45b78b69081e199a078c843100e2ec43be402980522daa04acb6b15f6243c40d4071939a161a035c5a711d101360268b6680bf212c4de81e2809b2db45b78b650a7e2dac5b4804d03ea058415e81dd00be0a9c11a8815012e091c5b8840f09b6225c0b6822100d622b42ba857300e212dc2a18447126a0f740968a1712e20bc2026cb6503ba2dc45b48ef7041a34243588da30d420e4c04a85531b2214a4095824d0cba0dfc6f98abf1bf61c545b7840f16d63f1400e883f1d7614dc5b2853f1f3e088413b81e716de2dc42078b650a7e08345b5801d04ee088404a87150bda20fc5d986df10ee01345b5822110ee1b7c5d987150bda20fc4de817708fa27a442681e30412223c38e8a7514ee1b444d28b9d0f7e04ec3b1404d824a2d945b5822110ee2ecc2f6883f0f2601344e28a310f262dac110871502c6057c586819b134a223c078896f050a1c740fb820503f9049613c87bf046e058c0af821107aa271450b8369051206f44e684a303121c545b583ff175629d4368802103aa04945ce8a6c83131cdc0fb82d10e3a0a1432887f9020607ac2b7886103121a62108c71516d617b441f857d03c62fb453a8a77173a07f20f3cf89060e248c0f38b6f16ca14fc3c982c483cf08444de8ea71e723c343058e1d0fc2184417283911a3e185c757872b1d8624544f28fbd0e4a079c7c888e31e2e3c0426085c484232da425d8b6f081e2dac2f68b650a7e1f44227845b046e09e40a9851d036d081653a8b9c809b2dac2f68425009a19e204ac09503ba2d9204acb6f16e2103c5b2853f041a2dac00e827704422da426285ed0e2a2f0421f85831326062c14e850f1676285c49e884d02e21f4438e8205046e025423782d4841b2da42338b6e84132dac30982210ef907b65b585ed107e1cdc40583ff14ea166c1ed81d4812b2d9422c8191046e02540b181c703f907ae5b58b7b17d906be42581ae83c72dac2f681f70e660a1a0ebc66b0d9d07564ef857e83a3231c2b041cf8b2e1b1a0e1c76b0ede14e20decb650192116451741bb82a609e20d7c76d0b321cea0cfc059157a1b120bcc24f131504f638c883f027a1dd20bac69105ed04de5b28921026e0b820b4c5ed1489059e42586df04f105263c387e90dde1ee209acb6b055e04d20a3cb1f0dee216c380413f951622ac50a86ed08121fc45d2413d93261c4a09aca9b0af9049e1248252822f2d8c4e986ca821f0bcc50a403180622da44e0410589460f8408240f78c4a210c53e40ef855a0aba075cb6d13b6248430c40c388061432051c43105de0652040cb650f3a2d9442d813c80cf2da425d82e3067a0c82032cd351a66131c35e82b080c705e40b380f6808b17e4199403196e200c400e804516ce0964546837116ca077c42d80c6808b0fac018801d16e2100c5b48b6704b21c5442182f710b62d945b1813f03c214bc25d839b0ae6052c1e082e7064221bc192835d0b8500c6018801d08ce2da2018c03116d100e60ef81dd110500c601c8b6710be18945b8803108061c545b7851d16d6210c2d18b571472142c1b6854512460bcc0fc8a6e80732da401c8467003900e65b48b67007218cc42187151c3a3e745b78b6316e200c4201851d1dee2dac7c484bb008a2dc425d8b67007218cc5b589bd10861c545b7803108060b145b6854500c6216c37b86230ac615cc3cc87cf16820bcc0fc87630a46))) (q (ReplayFast.packedGroup 6 0x29e5b48b71097600cc5b582e7159902763d4872b1566245478b80a680832db45b3883d00662da43c9846716de0ed400484990fca2d8a019cb7102122da45b3856b06da0d7c5b68b6b0e2a20f425d881300661e1c42d808b0eea2ff407d815912e6192c2c4403396d22dc45b3856b021201040d1815b0976204c4918da31b2207242a989991f121c541af8b6b16da14dc77b8f0d06da3ce40bf8ea71c3a2d943508ad30e9e2e0c30880e316d22dc45b3856b021212ec409883d0e2a0d7c5b58b6d06da00cc42f89db01c204e44a4878080670424020835f16d62bac28184f909fa2d9c2b581a302b63e2479c8f0d16da14dc77b8ea716d205fc70e8da31b2207242a989990d422b4c3a78b830c22248c5b88403097620f438a836d07923aec5b18d1f016a29240d2881f05ea1ea421e809d0e5624540198b6d16ce00241a0830305ee2af404b81e103fd00ce5b78f9f060e185c4f281e7035e08a40a78fb90efe238c78b8ab31d9e006c1ec80e7061a00ca071c01f10be04e44a48a6f0a8a0b1200fcda31b2207242a989990d422b4c5b884031d763a9c5b18d1f034a1ea421e872b122a038c0f888e31e2e007c5598f9d0032006c4f284a50ce6087a0d1c0d716d1056e084835f16da0db45b88b69097603ce36f8b67107a1c545b58afb0bda2ecc067828503ee29843368a20815b3a9c5b484e1015a0d1c0de82290a22079c1a68a351f39039e5b585ed16ce20f438a81d515260a1416f852c81c72dbc7cf830704910106360804081bf1cac12f40d996ce1c545a8404196d2042402080d796e2100c4c9891e81272d147868f16803f2d9429f8b6915663b3c768835106aa07740ad84790a16024c00f82c1047d029e471827880832db45b3856b00822a2c153826301ae16bc053825c81af0a9c5b38b690ad60acc02082ef1156273c11c8b7101b2100c25d8a8b16ca042446183c907560dac1b483a7132a26bc48f88e701ae008c2d881910222018408d85ed01c6039c06f824300ee068c079423996da0a9c020826303af273c5b3863314d2231c45f40d9854e01045b281d716d901065b78b6716ca010459a833e80832dbc0208b6516d2042451a8b71081e2d9c06c88628367185c5a2823881b325645b8836b00b2247c44a8023125501060208b6c80bf1d7c37f404196de2dc420782b3054e017c57d8b67107a1c5408488c301b20ffc020899502122bec46187d0808326bc5b3883d0e2a04244618a93096213ec020874b14c20a1a06cc6df03ee1c24143405f82120da41b58b67054e0acc5b48afb0e2a0f2416780d9006a0c641ff805e81b30acc5b88b6f081e0a9c0d98b6516c603640c8815f14610b3e15982a70212230c57d82e908f903665b387150f26218c5b0887b0f2a191406c42b386be0422043c343010d0a9e084835f16d505865b8841b087d021e54b891504c2058404382a6852f2ccc14b427984c20d341a3821e84bf2454124c6170473279410fc1bd043d04960d7812482132d9c0848b6510b61e1c5b4823907920ebc0da892e847304243608b64824b053c114403380660acc092845282132d9c5b481090e7e2d8c42f823908ee2d3211cc3c9036a0eba084c10916e100be011802e843f079c106c511045108163a78ad315ae1a820f8c6710ce606f4114851103ce08147d9895b0efd042608484030a3a14320ebc6df0d822d9c41e865f15c20cac57d8a8b04c622ac0c989a5045617940f8827903c2077404b82710472257c11e410982122d9c59a883d068104260848b7083672d9c38a825e82c31cac48a89e50366186c78b81bd1566087c00c801b0a2212440f3410996de2cec29f840f067503664888793166a2ba436f862910c220f438a8aeb03a2273c0b081d70dae1cf439b873914ea29dc38d82cf173a0a3444981090332125406c41b3841a27947d981b304910bd625189cf103d0a1e5b58285132a0a1c1cb85eb0fd509d638a885f04e9033e2bf80cf03a90ac61588b7085e32dc425b84d10ae50bbe5b1863f07990bae4e985af151622ac4f188f285c329d43b7873485bf19b4530404f9516013c17c42ab83321c7415542cd8a8a2e92161c9cf13d506966f98b6505860b3202fcb6b120a017a06cc0d903490b5e472869485a33bdc1d087a91dee2dac39585df0cf610420dcc6b11b4606e4163c553154d075e0eb8192858717746d18d910aa62c9455342bd952e0b1c31d42b98dda29543b486d4856f1d3c2a9812a8563100c48f42ad96d62db422f8b21050a0752072cb6b0bda06d440c89cd01c9073e4de81ce81532b4c05440ad9dee092c78b80ac854f3c5c31d891504c2238c1a3834d04910a7e5b3863313221edc23e429d8aa6053214dc8430c6605dc46d862280f301e42c2429982ee0bf43d84179838e191a054c43d02f202a2043c0871f11002e00581cb83961bca0a6c14d059a216438f40ad9dee02b214bc9d1143d0a56015841d15be0d62109cb6b12d6084a141c8d5127a285a140cb6b15f612fa136cb6313b6048212ec25d153109ae5b58afb142a0a1a131c9cf110d073e31881ce80c729640318198808b2d8c34f804484a7055c1a142518fda24da121c24316d5093e5b48d09049612cc5594243850e0a1425340ad848602f4056424b9d760bfa121cef716d6238c2ad80ad9d7602b2119c41f17fe07e2106c9e50c36) (q (ReplayFast.packedGroup 6 0x33c5b5804712de02545b387150bda212c5b1862510be1f84361869f0bf214f4022821b030e270c59081150f5a1ebc0c6836d06122bf40ea4047819e2dac0918b670e2a17b44258b6d0056018c5b285db0eea216c5b181b507c2273402880cf16d62da45b8809500562db403185db16c60f845b3871510962d943ba81b5139a26fc42d8b1f0dee1b8c44085ed028e0a141098587008e248a031c095019e2dac0918b670e2a17b477b884b005604a41f08063036a20444e68051019e02545b5812316ce018c5b48b710e260da477b812907c206d44e689bf0056204409987150bda2db420182b1124612c40fc82850486161c03082e9170a00844c340518eda014413e4063812a033c5b58ef702462d9c09984cb1f3a34242eb8d9104461b4c6d185290aa6067c2988e1d15a6093438a85ed16da14dc79c884b00561dd47538df305ca1d3c1d085a500c62db40678b6b0a6e02540918e1d1a12175c6c882230da6368c2948553033e2b4c298824d10963a9c3a78ef716ce1c543ba82e50742169409483e10266132c7ce8f39005603dc1f5838301a2048c5b3871516e200ac1198403096103460a78f890c223c3406f40639a3e018c3b6848d0b322ecc39980d111aa13842de8f89030609f44e182530d6e18444308293057a3c3407d406396da033c5b58537012a048c70e8d090bae364411186d31b4614a42a9819f15a614c4126884b1d4e1d3c77b8b670e2a1dd417283a10b4a04a41f08b710266132c7ce8f3900560e0c0ad8f8908061844258861702d22c4c5528abd158211dc59580630e86113c17487e3050a2e7437686d914b605542bd40fb8c2e03ea0b4cf39037a08a428881e713ca2454786872a82b7033c04a8b6b02462d9c09987150bda212c5b6802b06562bec0a781f70ed20ae41f3818314ea25842cd827303aa07b45ce8a8903f1053e5b58afb16da0664142887711260db41e5412996ce2d8c3128b6d0a6e387468485d71b22088c36981231b4614a42a9819f15a614c4126884b1d4e1d3c5b387150eea0b941d085a51be63ce40158b631a3a1a9c07b83eb09c20e0c12982bd122a098409484cb1f3a04c2099cb7109762da2098c2350c2e087a094cb7109762da2091cbad16d1033e5b3871516e22da404a84e716222d8c0da884b161e2d941328a8c812b34242eb8d9104461b4c4258b6916e22db40158b671c3a2cd46088b2d1666048c5b58ef70a6e17b436089bd120a05a45ca8b871d4e2d946f9880f022623642cd84171b462b4c2a985290e9e0b941d085a5012a2dc425d8b68812b033c38a8b6d16d624140e789bd0bda212c36f809515f610ac4d287bf02e2070c0f640cf9f12248c2ff84d309be033c094869f029d04a65b8840316d62db45b48d0916c6347c2708d330252153456a8131026606544b584e917ce2502067c4cb1f3a3a9c5b68b6b0a6e3bdc12982bd019e3c3478b414f90962dac5ca8b6d120a073c4de85ed16ce00ac2e086a30d4a269409a8213150615420a4c0c1017a2db422f8b2282732db401580ff0b2a1da4454839e82472da45b884bb16ce2cd4608812316e204e420186c116ca2d9c59a852103ba2db401584750fe2141c46189cf0df6192209cc6c116ca2dc40ee8b69099604245b387150692212c10c8403027104ee1af83a282732dc45b6802b0ae61fc408780fe82472da45b88b670e2a0d244258219004f10242b9802b0d822d9408489f309962db40ee85210fe2141c46181771156273c19b832f027e19245d2866904561d044248199012e058c21c81e1004e00144dd410996e22da420184bb05620b9c28d844b00c204ea07fcb6d178600aa07dc91513ca079c78b80f38f420492073c0b50e15029e366818b014d038e5f28b6681c30b0407f40cf845e06ca053c18515fd01be0f5877f00dd02764c9816a80df07d410640418f2e09c2019cb7116d2208403786aa805f2d9c2b5802f10b61e1c5b48033021220f436083a9093206d40ac836d06be2d8c5b5809d16da1c5442d8b1f0292010204ec46716dd01062d18944805f042401780d716d100ee1d0809c805f2d9c2b5802f10be01047c48f0d16da3a9c5b4817f1c3a368c6c881c90aa626643508ad30e9e1c545b880330212119c158892316de3e7417985a304660fb40538ef71706033c79c84990076184468e84a50c2e06941d0872b122a27940f381af045214440048476819f2db45b5828516ce18b44868b71080620f442b85c113a60e040ef878f0f0a06642a28277132a0e740b782ea814f100c5b484bb099e029a017c04116da2d945b3883d16d200cc5b1849902122dc425d8403005e0ac40538b6b1246230c38a83c90ace0184067810916d200cc5b18499074e0eac5b3883d0c66166419c81230abd033e2f689bd065e090c343867e814f082c030826880832d94053804106be0422020cb6b15f604245b6890d16ce15ac42f8b7108062da425d80410dbe20f438a803308ce248c5b782f30b4608cc14280cf0bd609d415585910a8a224c1a2839d09f624f403784450ffe07ca053c10916d200cc5b1849911862dc425d8b6500822db423382b112460bcc05380f315f62d9c5b782970212230c2018b6909761b7c41e871506ea0ddc1bc8365099e2bfc43289e10c8601844198a6110160b843f8845514ae288c502876d0ed6018c37c81b10519) (ReplayFast.packedGroup 6 0x3e7449184d307c2038479c8d0907421cac48a80fb13ca094c33984e102d204bc7d9406380560e0c2cc88d50b7a27144e18bb8802b20fc0268b71004e2dac5b480430e2a18dc5b184bb0bda248c0318161013a037c16e80fd0029018e013804916d2119c7ce804d16d62e1c70e8d090d62368c021883f0e2a08ec3508ad30bae044c6f98b650c6e347c5b1802b06823c347c48b6d0a6e3bdc79c8d91034a154c2fe8ea717060e84308872b122a279407d867304a605a408684e080c32dc45b4893f142e264c48f405196e2106420d80de80932da45b88027009a00ac195805116d62bec5b685ed107e01244b78061098a058404a80df07c210641b4857301ee0f2a030cb6d009a3a9c6848b6b004e2e1c6d1800b1c3a0c042eb86b1107e010c015832b00a215643c3846315a61d3c02480c1017a131c6f98b6516be14dc77b8f391b221c542a985290a320b9468f83a109c21694031815709963e74786808680a31c4c312836d16c60f84072404996da01345b48b6b16e2009c021802b16be17b441f85590f0e012426283a502c201441f080df000210641b48a6906fa164c0a786ed019d01460268b6b15f600ac19585ed16e220fc0218b6d16c6034428c83d7127217d41398a1510ee0ab2024c83f009a2dac01380430ab21e1c5b28afb00560cac2f68ef716da04a45d987150ae201241f0820f10ee053c430871d03da0ae2026c02700862da412c8b1116c61c5428c404793ca01ba013c047004e179c0d08b6916e22db45b5896f137a241426b89e914fe10ac2cd853305d2100c04c40478c6620fc0218b7101c6263c0ef8370804f009c5b48043008e2dac5b884030c662db448284c50952073c0d5829f0a3a21cc53440478e2a009c02186330a3201845b1402780862db40138b6b039e075a013c633107e010c38a823b16ca28440158b6916e20d2410c804716da038c4c7878f0f2204245fc8661004e2dc45b48419083604ea013c7f1027219a43f383ff004d011e5b1883f10ae010e5b3804716d2058402880430e2618941b480df16c5010e5b6804d008e2da4028804516d602ac060802b017a051c5b28b7102c220fc2f384c50806248c06b8715169e040406f82dd002a0c940214101907e179c5b185b3012903de1748043064a0b5204acb6b018202ac05e8b6d16c61a7c15686e104e501165b68b6904b22c4449984a3008901460268c11107e179c028406996da2d8c42f811680a300ac4ca89a1135219dc08c8101054501360238b6916e201340b5818b08060e9406b8051012a2af41b7405181ee01440238b6909c62d9c5b8804d01ae1c4c79c8e1d1a121ac46d1816b027a1a8456985d702261c544918f89107e0e947ce816116d617b477b84c51d4e1d3c03480df05ba03f400a40699c3a34243588da30d422b4c6f98b6716c63474353826503723c3447c806881fb0c9402140f7808e2d9c5b8816b027a2d9459a8078812b2dc42018a7b16da29644e4407996e22da406b851d01850136028804716d22d9c41f816116d617b4015832b009a01e406880df00020da440c80f680f301440238b6916d62d9c04a866500561bb402683a516e2131403c80a7081212a44c98abd019d01e6028804716d2138c5b58b67012a2db4371802b0dda0e945b88b630c5a077420180d7134e01e207bca1707aa235206fcb6916e21f145c28993141d03465b68b630c4a2f82067cb6d00562f8c28288ab0599029e5b483a516e205842628b6d142a043c53d84ab0832264c3e2407994f601e204ac051009a011c5b48b6d16ce00ac1958b6b15f617b45b884c503321644142814f10ee0d1414083e11216241c139893d16c61a4c40c85a9063623442f8404d96d62bec5b6804716d22d9c41f83a50bda2dc4262802b182226f44828b9513d22cb4599804d16b2235423e841d02f625b437680430ee60d1436a87f5026a2a0c1358a03035101465b48b71008e13145b6802b00a22c442738b63036a176c5b3883f10be100c0ba8a8c80d300ac5b68b6310be11941c183ed1706184430b81bd045214440f389e5122a1cac75383a080a32d9c02380510e3216fa028cb71008e2cd45a8805116c901865b48b7102c20d7c1e0813b08320c7c5e040518806029a024cb6d06da09cc2cb837c808f2da45b88b6d012a033c5b585ed16ce011c05e80ab034225bc02883e100c603dc20182b1009206d438983b1137e273407e836914fe090c29982e900c201a45c28021063901265b48b7101ee248c7c480cf012a2dac0918b67008e018c68485d71b22088c3698da30a52154c0cf85311c3a2b4c1268b6d015600ac05e80c1028e0b942fe8df316ca131c4b785ed0a6e3bdc79c884b1d4e0e842d2861101a2347c2708253057a245407d8aa512a2037c1748153036e13e4560893f009103ee5b489231e7207c44718f0d1e2d03465b3871516d617b44258b6d0fc214f43d780d081ef033c04a8b6b02462d9c023805107c2018c2658f9d1a12175c6c882230da6368c2948553033e14c470e8ad3049a2db4055802b017a03040a382e50bfa37cc5b284c712de17b429b8ef71e72212c20a86df15f63a9c07e83a1036a16940688d1f09c2094c15e891501be098409840df96da2dac4b785ed15822b0c10181d502162c82068c0c1015602f45b5885f055a0db410d406396e212ec5b4405196da)))) (q (q (ReplayFast.packedGroup 6 0xac005803113e22d9c0048b6d1626006c00e8b6310be089433080ff0b2a12bc50a810f11522a0c5448a7b0bea106417b807b1076211c0ce82af03260844370404b90b60352024c3e116e203840138b6902c202c420c84f50aae2cfc1de8b7116d22e3421b879709a601ea022c00b003a009c5b48b7102c21314015803113e20f041d1841905b60b641ae871514f62f04254832501020c8c0ee804a80870064005803116d62b9c133802b13e2006c00e8b7116ce2db41f5871516c60f8450b83ad07aa0324062877d01e210b40878a78807700640058031006e00ac4f88b6d162600b433088ab0b2900de00c8b69006e002c0158b6d0032246c5b483c1006227c4589800b00622db401588ab1516014c069403796220fac5b1402796d20584013402d96d62db448289bd001600c405e80c10051007e2018a388033006c5b3800b003a00b400c8b69003e0584013401f96da002c0188ad7003e2d92013cb7116d2264c509401996da2d8c4ed85af10aa0344015800b00620b2c330801d00322dac5b48b71098a2a2c0b0803b06da264c14484ab07ee00dc1978a15095a0c6c1ea802680772db4005803115ae007c5b2401980162db40188ad716ca07745b88b690652006420c841b02760342016c00b003600745b38b6d001600c45d9801916d61c54016836d0076281c5058a0510ee1f8c4b7822c80772db45b5800b006200ac54588ab16e22854142818901fe16742f48a19143615fa016cb6d001600c456b801f16c900660058b6d00622b5c5b281dd16e200ac5b48019064e0ca409f84090832106c07f813b00d20112013c00b00622db401585910efa066424a88f715e1007e5b8851d0185006e5d68b6880332da40da863309cd0056330813880172d9c5b48b71002a103c00d8715001600ac004801916da248c22e847108da28d4302851d1462077c0fd885b009e113200dcb71002a103c3338b68802b2d9c5b88b691c3a006c25d84030d2200ac5458f9d003200545b585ed001606d45b688ab0312147400f878715ae1bdc42d80d517a61d8c0a28701050a29940b9844d03f62fec1378070803f14745b8802b00161894004801516d63bdc5b280c3013a007a00dcb7116d2100c333401980162d8c3128b66802b002c0da802d09ce2da2005cb670016013441f8b6916e200b420787150eea2d9429f8b6b0bda00ac00a84bb1246117423880190056002c5b4892308e20054026883f0e2a1dd45b2853f16d617b457d81dd046e059c3c9833e803300643c9826715d6113c174815d142e140c27c82370376113200cc33f16c900560058079009a20fc5b8840f0e2a1dd45b2853f002a00ac5458b6b0bda2db44558b6301a2276c2d7823303ba23a42ae822104ee1f1a005c01900162d9200cc83f0e2a1dd2005c00b1f3a009c015804d16d617b45b8802d107e2db400c886304ce2bac55e84f10dda100c04e806105060a1200cc00b16e2027428e80c280173e7402680791c3a2dac77b883f16da1c543ba800b0b5e007c4318477157a1d4c278400b96d22dc425d8b6d009a2dac29b80151d76342403c86b11b46072c6c885290aa6067c2f6883f1d4e1c543ba8e1d00160c0415b8ef715a60b9421e85a50f5237cc7ce802b151600b479c88ab083e0064589886304ca11dc595826715d62cc455e8d1f10a61654127829500ca0af47c484e1122a18444f28673003625bc0ea80cd1641006e5b585ed1d4e2db429b8ef7005a3ce400a8ebb0ef2018c54a81e70b9a03ca00cc0790e2a00540158b6d009a2dac29b8ebb1a121ac46d181cb1b2214a42a9819f107e3a9c3ba8e1d00160c0415b8ef715a60b9421e85a50f523e740168f39003201e438a801500562a2c20f8b6d009a2dac29b8ebb1a121ac46d181cb1b2214a42a9819f107e3a9c3ba8e1d00160c0415b8ef715a60b9421e85a51be63e74013802d1e722da420a80dd1e1a010c168803b00de245435a8d1f04c202b200ccf890c2201d400c801b094a185c024401f96da14dc00a8ebb1a121ac46d181cb1b2214a42a9819f1d4e002c18082b715a60b9421e85a50f5237cc68f824f057a00b479c891504c22da4491802b003e1054098401f9f123c3400f407596d200b44918b6d0a6e3ce455982bd122a07c44718f0d1e2d012679c81bd045214440f389e5122a3c343954027809a01e470e8d091b46002c3588b6d16d614dc77b8b69002a175c0158b630dca01d42ed8df308c60b1c7538ad3015205b42d288f9002a00ac5b68b631d4e034416583830b5e012442f802d1e723aec2028f0d004d01e65d68b6880df2db44ed85ed005a00ac455814909160db4113404d96e200b45b6802b16d22c445b185db151a012600a8b6d16e200ac02d8793066100b6016863316cd00b65b380d916ca2cec03c8b6d00922dac4828015139e2da45b889bd175a03645b2802b04c6075c5968b3b0bda20fc46a8715052e155454588ab03120b14128802d0dda25d40fb896912ee05f409a40498d822d9459d8a8d16e1010e7ce80271762281450a40278ef20fb401d401596ce2dc400a8713013a01247c480271e72010c786804d1dee2db45b585371a122da45c386b10bae387426181130aa6368c0e58d910a52067c09582e50bfa2e0c3088df316ca1c5431b8b6307c200540da83b1078e347c015883f06823a9c5b88b6908ce) (q (ReplayFast.packedGroup 6 0x2d40118b69005e076c1e484bb04ce00d45b484bb08062d9c0038b6f166a1a4401e8b6909762d9c2018691166a1474001802f02ca07740038b6f0012190400e84fd004100f602d84d5010500d639f881f12b213f425183e511560a843a081d304de025c050806513061a440bc402386d602ba010c84311bd005e5b3879d10b60732006c9f916ce005c4fb85e2800f2d9c000800709b214fc2078021016a0f8438a8035005e077428e8c0514a6003408e80230512015c088811b003900d600380210002271c5b4402382be019412280a280430fac5b1401d96d20f24033400d96ce2cd442182ba800f003400e8007016a0fac5b14017957a2b242894007800e2d8c1f54007802e003400e800707ba0efc1d84007801a00742a18007046201da003c00d16ce110c5b5826703ba007429f840f0a3a1d544ac836b005e019420081c1032205440208b67081e14fc0ee875506d62564006801d0a3a00bc0328191033601ac200815103822db402c802308862dac13383ff006a0ffc207853f03ba1d541b58959001a007428e802f00ca06442218b6b04ce2d9c5988b2b154a2ddc5d580070042121415a864f03a900d601a8b670e2a025c0e38569057e058c3ea8236806b00f45a98031153e2ad411b81630e5e03a40ea803516d101060308b3116562a94558804116d101862218b6b16da003400e802f03ba1474200815116ce103c29f875506d625640328191033601ac0e0805900461c54133803d00c22d9c0188ab5046e058c315872e80c32d4c04b81c7117900f65b3871512de25ac38e803d1006194c39c403d96ce1c5445e4023801a2d9c38a854308862dac13381dd002e007429f840f00462cc45958aa5156200bc28e8755046225641b5803d07fe01841ee83bf0761018603b8065032215cc2c18021000e121415a8b5303aa025c04681c7109e152201ec1dd001a0074118851d002e00bc2a1803d03820904123806107ba0efc1d8403d881e14fc0ee875506d62564006801d0462005c2218023013e150c01e8241048e01841ee881f16d100f628e801d16d600bc5588b67154a2cac598826700ca06440208b68800f0ffc0ee851d0a8608c403b8583004213445b68b6b00c2047c10b800705520a4404282c9011a07541578a7516d20f2403c803d0ffd01de120824700c3103c25a89b90ae501065b6871516d60bd425d803503ca1db43b7876901de1ba44aa81d48047008c0af8163001a2d9c38a854308862dac1338017003a103c5b483d9103e0a2c5b68a490946066c0308ab905fa22942b6826f0e82025c5dd82f1008101865b387151086162a011c00d16ce1c542a181dd002e007429f840f00c22da41ec8a4905e21e5a00bc00d003a14fc0368b67166a077438a801702be008c030854316d20f241ec81d280c32d9c415880d046d008e1f58b62802f0f3c2218b6b16ce2db400b802303a2018200bc00d003a2d9c5b68b69017e103c03b85770b622f64030400d801a005c00883ce801b00340c78398801b01f400683ce80fb15d41cc40138002003400980bb051501ee5b18b6d01d611aa03cc40f0976121a03bc2f307bd01d61618b6c80e72dac1c4832880e32eb45b4406f96ca2d8c2db82d280db18cc5b3406b80b20bf2034cb6909760f2428e840305c601dc27d803500e6024422a814b051202bc493406583b21202031c85b16da1c5404587110a9e2ff454282ae807f1db43b4894480772e7401d401582d600040178015007e1a2a030c8430531017e4fb8aac80a7197c59a84d51601014603e821c809f2da41e48191006a01da026c2f307bd012e38a81990e3a169c02f81fc809318f4323401d80160072022cb650dd60dcc0a1876480872db41e984bb0e7e204c5fe82c28037216c3dd801b0e2100ee4b5828512a6255c466806a806f1d9c0964031962e2db2016c0b70ece154c4cc4027966a2d9a00dcb1716d900665b38b2b108a231200ac51d00fd000e005803080032da4000800b0006119c00e4003975a2da2000c02b001600c400c89f1003600745b88b6916ce00540688bb307c213140588027005a1c54005801d01a20f845b880310056000c5d9804516d620dc5b280e116da2cd44a787a70f4a077c4de829704ce009c5b481610162131405c80b313e200245898037011a012453d8bc10952134c01d80011602164c2cf869b133a1b9c1dc83bd0f2e2e34279823f046e025c0b181bf0ade0cd45bf8969154500ee5b48b91104100de5b5800b00622db401588d5085620ec4238801055e2a0c06d402d942e0eb402883d5077a1c5453d8bc10952020426984df00961e5c0ee8b6710862d9c015800900160bdc46a81e1011a08542798515047e2df407a828f034d0056015800b006200644f88b670012387468485d71bba02dc00d86b10ece2b4c5b4801d0302368c7ce8b71082a2db401b835f06da0da41b584ff16d63bdc7868715104214dc5738d9110ee210c1f585530a523a9c17b8d1f029a08141d0885b17061cac5b28df306960eec12980931e2e098430b803b001600c45b3802b035a210c4f88b6d16262cd401680a5002900ee79c88e3069a079c0928fb903c6173c49185cb021e01b201bc02b001600c400c89f1003600745b6803716d6099c57388770076010c0268a17014e0f5444c404d96d22dc401b803b0086131400c8b6b04ce) (ReplayFast.packedGroup 5 0x2d9c004800300262da2001c0030036065c4cb818f16ce005c5b5801916de136c207800d16c6001c5b2885d0f3a00c45b681070c0622b45e2838f124e10bc2b9401b800600645b784db081e0e2a00cc01716d600345b180070bb22d9200bc017000100265b2879d00622db448d8008802f005c0068b63000e2d945b3885d0f3a00c45b6860313b6071445985ab158204dc0e64017801a2d8c5b381b50c7e1c2a008c051071900365b48001001a02d4001805500261cfc216828b0a06265c0088b6d009a0fd410081630281004605a805501da0a2a006c027000e2d945b3879d00da216c2c6400380062d9a004cb6d16c618fc03740038e2a00345608b6d000e2d9442d80090806000c5b484bb061e12c403d8949016a0bd400d400d800e2d9442d879d0e2a22f2004cb6d000200245b5800d002200340038b6516ce216c000800916d61e741af85f30e0a016440c80c6802300440da8a428023001c3728b64801b001c5b28b670e2a2cd4036801680132d9c0038b6500121e7400686231072216c2c68b31166a2db43728b69005602d40038b6512262db4045879d16de0064207871510b6099c01882f50e7e006c4b984fd1292012c54288ad0e9900360048b6f081e00ac38a800716ca216c3ce8267036a00343008b690792004c0ac83af003600cc5d9400d800e2d9448985f304ce00c43ce880900be22540048b6f0e2a2b9c56c800d16c620e40da808b0032103c015885b0022285c1d884fd094625cc031889d009500461e48b688013001c5b2885b0f3a2b9c17d87f313e2002408186230dee1c5442d8a8b01162ff415f81fd0e5211ca003c00716de2d9c004801d0022008438a803516d900860208403080d00460208403080e00440108001003a001c0118a7716d2271c01d402396da008c5b387150022099c0108001000e2dbc00e89f1007a0084000849916d100f65458a1504aa287401d884516d21c2401e403b96de27c45b68a8b04aa293c50a88ab16262d9c38a80b504ce151c1d884a3020a0a8413f87410075010625d8b68807b02d440f8b6d09460bb2011c02316ce00f45b48403136100f638a8b67003a001c5b78009006a2db2011c4030002008c0108b69079200cc39f403596c6217c5b78a8b13e22c4c450826c80232dac1af8001078a00840038b6f003a27c45b3800916da2c4c2b5871507662a2c45080e716c6217c090400f801e0044357402196da246c0038b6f16ce2cd4000801d0012014c26a8b6b078a02245da86ad05fa0fbc38a80a4803b008400e8b63000e2dbc5b3800910be2be417b40218e2a2d9a00ec51d03ba001c5b78b6d1626100c0018b670462))) (q (q (ReplayFast.packedGroup 4 0x2d9c0ee8b6510b6077c5b186030b5e011412d400b8016248c5b4400b85e601c40058b67000201c438a8011000a00640ee800316d100665b2885b0091002e5b7800b0a3a0062005cb670e2a0004008890516ca2ff40458285072a2294005401796e2003e5b38b6906be000400d8b6f001e2db400d835f002e2dbc0388715000201b40458b1f00861b9200bc01d16c9003e58880170026003c28f81df03ba10b401184a30055006e290835f0196006c5b28b6d03be216c38a802f10861802017c00116221c2c0da86e480572d8c5b28b6d0c0621742e986dd163e137445488a30b6e178c047866e80433e24183802080530cb4592401196d60224290835f078a0042013cbb30051005e000820900020d7c290800f002d002e14d8b668007000c0004009805e002a001c0030011007e001801e8047000c03940218006011a00ec0031519006e0018b288033000c1fc4017800624a2004c01f005e0f641e48b6706da0d7c5b58b6d001a147425d840313820ac4491850b0d220bcc04d854500122dbc4558a250b021d0404b896b0e3a191c2a881e110b62d8c5b280b500d2294c0e9827b047a07bc2d881be801b276c21a82f480130d7c5b5836d0a8a2d9c29f861d16ca2ff40458710800f001c5b6400380062dc2003cf0d0a6e2aba001c007001a) (ReplayFast.packedGroup 3 0x1e0078b6a800b01c400a8b690006077c0008b6d001a0f2400880091bba368c1038b650032002c7cf8b6f002e2dac29b8ef71e1a2d9c42d8df1000a38746c88553011607240168bf115a600dc0098b83087a1cac42180c70c02195c0148f39075e2aec48a836d04c225cc12b89d50496001c1a6861b004e008200cc1b5168d004e6ee8d9116ce2d9442d8e1d053a00a406340118e2a2d9a005c01716d62d9c5b2885b000201c45458b690006077c38a8b6d11562d9458f800d00ba17645b180d50eae1c3403a836d0e7d00165b68b6900e22d9c38a8005000600445b4800b00021cfc1b4800303d2004c25d804e8023)) (q (ReplayFast.packedGroup 2 0x248c5b4400196ca00245b786f7000e2e1c5b68b6700021c5400586030bb6009401c85b508061474543801f1636049c200814b0512066c5ba89db0549002e5b28005170e001c0048b6f16ce2db45b18001016a0f8407c87150dee216c0058b87000a2d9c38a8b6510b60b5a005c03f03f90026002846716d1) (ReplayFast.packedGroup 0 0x16e200040ee800316d100065b6800500022d9458f8b6f09b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000090000000a0002000000004080020084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000090000000a0002000000004080020084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000090000000a0002000000004080020084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 101, 115, 122, 157, 173, 175, 204, 207, 234] 0x400000090000000a0002000000004080020084004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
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
