import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1722dc53897)) (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x10d1a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xea1a432825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x420740c815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1887092ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43d86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0xde1a433827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1776e75cc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x5702e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438861) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e6f52a6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d857) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1558fa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619c31843) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x79072)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xc217c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da374668c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15687c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10817b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1528f4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5b036)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x63e)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(finish h)⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c668cb)) (.fork (leaf 0x104169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1548f8)) (leaf 0x1f22e45a839)) (.fork (leaf 0xd619431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1101f7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3282d) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c31847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15587a)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11620c05803)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f859) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x87)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a29451825) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xde19c31847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x188f0a2ac)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x185703604)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152874)) (leaf 0x1722dc54839)) (.fork (leaf 0x10218428821) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e18d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e434839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x5a034)) (.fork (leaf 0x17a2c45688d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x154878)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1161bf)) (.fork (leaf 0xde1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x184f022aa)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1776e72a2)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12e25449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17def42a6)) (leaf 0x1722d454839)) (.fork (leaf 0x1c619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1568fc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x6604c)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe619431843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11518f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x108175) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1181f7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d45d8439b895630842564397933606a21c9c8dd15b50e364728ada86f707542d743778ada2ed21b9c8d9114624621b8c30d060e069a1b7c66f17610d6e5d481670a3e078a17dc31705f502160428b4517610d665d68b6d10210d5e0b384a486932ed43ec833b968a2cba19bc1b30eba1e443ab43358502304c13d41e783ce2ea2196c86510d62f0218ec94f18e6254a181c95f12b206b2180cbaf0c42257c48e42ff886215d217ec9cd05f905d60ba89b705fb27440d642fb8622069a042c0850fdd0be63358bb085ef2eb42ca809704610bd62ca856885e722b455c8a8685e325f44c081a885bf15a416dc38b0712069a0bacbb1136605d44db425f92f6097a16cc36306d206aa169d05d20d908a61148eb4859b08a475942cb84523ac2164c2291d5d0b1e1148eac820304046e442c58202371a161c1011b890afe0808dc2857b04046e0420b841636ea15dc20b1b710ae61058db6856f082c6da42af841636ca110c2211b390aae1108d9a855308846cc42a58442365a150c2211b290a761278d348533093c6994295849e34c2145c24f1a5d09ce1118d12845708ac681427184563402116c22d19e9095e1168cf2841f339412b820f19ad09be12b8cd284d72e8c31c4269973e18a20a8cb9d02a1015e5d0805684cb0b644598bb284bf28b44fb4255870a069a11fc1b10cca261c32d42299d52000475541e383c62ea2113ca6d14de06a2023cbaf067e011c1a3409d8d1202745d642219b2206cc6c9420b9b5e36c40b4c1691751081e6cf8bff1b4107be6e58dcd03bf066c5d441019b7a06dc6df400b801635dc6b2400b84be04041278d37048634a411f8d190456342410381ef0416088411381df001641ac8348c988017002c65341df83be32d2113c227197d08861108ccc8417082c66e41ef83de33b2103c22919f504061278243044608ac1168d4b1a9a34ec69a8d251a4e347468a8d0319ea0954107820719aa335c6688cc50202330a12acce519c2095212fcd611aa1095e12b8cc1035e330a12bc2071989095637f8ba6849f34ac0da8d2c8487088c11f8d168447090c1278223041e081c6738ce919c2335466b8cd1198a03fc661424f845a33da121c22b1a0908fe11f822d045233e211fc22b1a0d08b6677800319e108ae67e81b119fd08a60f7822319d507be10581ef19b5082e110820b1995088611382211979089e113822920d2419c64b422980163292113c1df1965088e0f7820f19b107be10581ef1991082e110820b19750886110822320ce419464a42238016328a110c1df1961083e0f78207198d07be10581ef1971082e105820f20ca418c649420f80163282105c1df195d081e0f78cb7040e082c830905f191d082e0058c9c840f077c65541ef83de081c83190611921081e0058c9e83df32b40efcba11951002e5ce8c9a8013002461e800a83b3002461d800a83ab002461c800a83a7002461b800a83730024617800a800f002460c800a800b00145e88006836f00145e78006836b00145e68006800700145e58006800300045e48002836700045e38002836300045e28002835f00045e18002835b2e8c5cf8bbc83572e845ce8bba83532e7c5d18bb8834f2e745d08bb6834b2e3c00541a3970a002a0cfcb1b00150646523800a83172914005417b91ae001a0bcc8d5000d05de469800682eb23440034173919e001a0b8c8cb000d05be44d800282db2264001416b912e000a0adc89500050566446800a82a71e2c00341458f12001a0a0c755000504fe3a98002825b1d44001412b8e9e000a094c74d0005049e3a58002824b1d2400141238e8e000a090c69d000d047e34d8006823b1a5c003411b8d2a001a08cc691000d045e32c8002822b195c00141138ca6001a088c651000d043e3268006821b191c003410b8c86001a084c60d0005041e3058002820b182400141038c0e000a080c605000503fe301800281fb001c300800481f7001c2ff800481f3001c2fe800481ef001c2fc800481d3000c2fa800081cf000c2f9800081cb000c2f8800081c7000c2f7800081c3000c2f6800081bf000c2f5800081b700242f4800a81ab00242f3800a81a7178400440d18bbe0022067c5dd001103362d680088197168c00440c98b42002205ec53b001102ee2158008817310a400440b7884e002205ac425001102ce211800881630c0c00240af86020012056c2ff000902ae17e800481530bec00240a785f20012052c2f70009028e17a800481430bcc002409f85e2001204dc2cd000102661658000812b0b1c0004093858a0002047c2b7001102360bd8004811305e4002408782ee001203fc175000901f60b8800480f705bc00240798282000203bc13f000101d6058800480e302bc002406f815a0012036c0ab000901ae054800480d3029c0024067814a0012032c0a30009018e050800480c3027c002405f80fe000202dc07d0001016603c800080ab01dc000405380ea0002027c071000901360378004809301b4002404780d60012020c067000900ae031800480530184002402780be0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xac20e9c51703a612f41b68540847f0ec461083b280db1b143e9823e80c301b403083ae8c97018c03883ae8c9327e462b8a0084fb09e4605827c8ae72eac3fb8c4b0fe905f60db84b902ba07c40a6817c8adb2ed42b98c130ad915c62b88bb48ad315a45da46478ae62ed2322c8191759190e40a8bac8c831fcc5d5463f8fe22eaa31dc817175918e64098bac8c6f000444e4631950e2eca0eac1d5170d176e0ec85da81e303c45d2462b936a2ec2314c001059d189e4db8bb08c4b06e4526462392422eba30fc91f175d18760d98142885b06e42164619836e1e3230bc1b1010103ae0758ba481eb03d45d2461181da2e92307c0ef174903ce0798ba4867f0cfc5d7402d835e00b20f4c1e91751183619e8bae860b0014182447f88fe2eca23ac475176511ee23d8bb288f311e45d9447d88fa2eca305c1d30a8107960f28ba880e7000c03942c183661d5a11ac235175908de11b8bac846708cc5d64007800e0b0211cc23917590d1e1a38bae868b0d145d7434186822eba304ca891765181e5458bb28c0b2a345d9460392322eba300c1d9171917fe48e8bae8bfb2cd45da45fb80122e622fcc7ef175517de5418bb28beb2cdc5da45f396662ed22f8cb2f176915ae2b58bb48bdf1c6c5d345ed8362196a2f5c71f174d17a638a8ba68bcf1c745d345e58e2e2e9a2f1c719174d0aa600485e2852b12f42618bbe845b0aa414a8d871aa22e9c6b28d6b1aaa08b4190cd390d8634ea14ac2951ac90c6e18d8321034d17862cc8167049d10f621e81a68bbf01340d545dd95be31dc56b456f8ade338a14ac2951add107e20f90308bb3107c81745478a8e343a29cc5391a3d175e5d888af143e26ca2eacad715b6106c484860e8ba7246c5d743ff97620fec1ff8baf115e26ea1b5cf1b06d63c722e8ce53104a39522e7cf6b13a63db2053cbaf067e029c1a045cd800a06aa2e5ce8f05463a322e4ce611cc6394c72a8e47182a38fa2decf1b12c23c722dac9dd178116be4088bac86870d0c5d745ad85da12ba2d5c167095916a65d7834717aa0d0a2d3cbad047208c425680650919169631b8ba68b472bbc2764525860614940d641eb83d62ea22d0c1631751167e4e789cb178116763378597974a03d45ea80f08b1f16641184359975a1a1c1ac458b8a46061427a45898f221e5c0d442a385462eb44418ba68b0b0a2413c457b851209e414cc21f043a069a139c7990f3606a2127c5290935090e0d7860e84472ebc46e8aed124108865d587f718ba1fca105c7610fdd081e5d6877b103e2052080c987130606a206ec9fb18fe27da005c2070af60404105822b1b5a088414c82730016088c121824f1b1a363c6a885851a7235ec68580dd174916166898d270b0a34ec6be8d1d0dd62e9a2c2cd351a4634cc6a48d5d1aca35ca139c2731a8635446ac42999aa20a646ae8d750016363a2bdc1ef1bad081e6f48de70af6081c6ec457b845636a415d82c5055707bc6ea422b855615ec14a8d7504560a646af457b9b160a546b78d64852b08ac6ac8d50845b083c69f422b841e09cc6a2420f852a15ec2c2822b045a15bc10745858a8e34422bdc5391a4115be5d38cdf0c6e33822b1ce9b000e3a722b0ced5000a3b5a2afcee311f63b922aecba71f3e28fc7d044938aba124c5d9900315fa40022aecbaf2002144c8014493a0021124801441f883e40b4249902a883f107c5da454fa09a0764827429da0aa002482b429984e6352414e853904863492139c2990a9e151c139454f8a72348a2a3cd0b17560dbc686453f9d920bbc763423184622eb229ecbab16861dac3f7453b82ba07c40f545399a36027468e45339e2a3ca47958f1b1e3a3c3c6138f068a5f06b40da81aa8a4b22a449045219042207c181451d80020c3c280451592da2f02287c94b12aa18cc26e81ad12ca2f0226ec96309b9140e5858ae915b9140616a82ce89df2eac3b58bab168621b43fa44ed95be31ec56c44e38fea2eaa26ec9690359136e5778adc89b3237426bcaed15b90df61be8961175d13565d58b450fe1134e7f284c11fcd13465d98a8918de2a2a267c9b1176113363f68baa89470dfc1ba81aa89433dac7b689e5176109561c08254847708ec5d644938af6124c5d9449d8ade2ed2051c3ab01460ec224dc2ed094912660c784ff037d125e52c8a5b0351124e5aa8baa892321845d2803d01dd123e47688f30351123625b84b90355122605f80c3034d04665d3871902321c52237c9b3176111a65428bb288a73f9455e8fe688a327844f381ac886f2b5c228843715ad114652e8bb28893143c57b8bae888f2ecc25c814d08f510ae0c0833488530b9425b8427895e300c2544425975a057c12282328847289c5188bc0872f26741cb442191c206a220fd02b205a2d1c5d8441d91c629b456c441b94ce29940d444179c0a386a20aca331405104e33d8816881b311438f41ed93762ec20f3cba903da300c0f34409a02a074c80b43f9981e09e21d2c29f07490fd60d688a91375027604e8ba687d73cfc7a943e99f5606e47d643dba06e0f6a1f3c4430ad10f8e40d8bac87530ea482043db875240fa093c16f024d0f5e40f881a879b3f9425d8fe6875340ec0ea903c874f1fa43f381a8874b085413b41ed83da2ea21cfc95b12ba2f021b9c373175d049e09381a8873b253463a894a82eb) (ReplayFast.packedGroup 6 0x2bb4527873a8e8313f42c5473f850e0a5c19a473d96ae2ec208dc5f90236138a39dcbb30dca1be2384c31d0e111ce63788bac8baf2ec45a985d68e6f15a42ca8bac8183030406281a68e5f09945d8472b975a0244119806f00d603ca394cb0b15ca2b82393cbaf09fe00f419f4237846a300411b47258182031436947238dbe07aa390c769159217da38fc77b0c891c7658985fa8e370854373471985de271c1d5471795ce2b8238acba5006e04e43074713837e2ff40e246ad814e1b3c0df413d860620a4356413b827a04ec5df4711813a17a2387c8a1116a18da386c61b04851c2e21a8433034d113e538844f17691c260b385990bc2254c4a782ef0a561292382c34118360d1237ecbb10cca2d4c5d888af0cad0f5e5d6877b07ad1bee0d683031176255237ccbb30c0a181c4558769035905de303817708d11bde3b4863e8deb229431b46f390b61e5442b45258a4a2eba378c67b10421bbe1f18c5f0c751ba64518540887b294c21e46e7818e1b2a372cab9157606b2371cb430be108ee5d6823917d608ea370c79515de2b8a21ec8a70a8110ee21d843c8dbf0a6c1568bbe8dbb00c4062818300591b6e17586288db305340e1407780f201dc2b446d7976a16542b486d5843608640d3416182c21872369c44d0896069a368c1bb180e06f2367c1f103ea06aa366c79515ea13b2365c29f0512060414145a38f2a168a364cbb51682295c2f846b58066067401646b38d6e17b2358c323064a069a357ca5f14c206a2356c39f104e0c0a355c8bf0c6d1aa647c89f68d4f283c5d8426584ca22c45d746a59ef63d7c7a18f4a8caf2ec4504846e8cab3f1c7eb42cb9f763e5c16546539ee23e0a328c2c71ec1193e7a38f608c9b3d1c7ad463d9e423cda2e5cef71e15158e77b8f108abf158c2af45b59cb239b22d6ce591ce515be15e8e428ac338b4721454f9c5a3922157c2af1c3507be0f78df68a8f37746fb453f83de37c229acddd1be114be24986571ee5124e16386551eb90b1e16386531e910b1e15c86511e710ae614585cb1e450a2e14585611e190a2e249828b05720b1c75f44938a7e3be2145c41f0516193c742441f883e1934737441f883e16d472d441f857a16b472242bd857a15bc71742bd855e153c70e42af85420af470342a183de0abc6f941ef854207bc6ef42b586fe259c4b883750a5d076643581d914362c045a88b8c85672e2c31e426f856a0aca02ec2b500b9055629a8154841f083c6b5826f0a8e360a150c20f0542124c6b644098812107a32fc4090cbd196632c865e8d473f8c7f946a19fc23fca34fcfe31fe11a767f08ff08d373f047e946999f823f4234bcf8f0a1d1a567b48f7e8d273d9c7bf46919ed23df2347cf671ef91a3679f8f548d173d047a946899e2e3cb233ecf191e5919e678c8f2e8cef0b2478142299cf208a2339ce7b045119c67288e648cdf393c732466d9ca2399a334ce231c71199e7128e3a8017002c709466380163842107c663041e3502331cd3d1aad0a76822829c858b410c14e42bba08a4122155d043209108ae1158dfa84e308ac6fc400b8456002c6fe422d84e23782115c66305560b1415d822d045636aa331c2711bc919861388de2853b411c14e43a9a0720ea220fd029083d197e813841e8bb340942ec465ba0461762204cfff081119667fe84088a733fec29c455d9ff214e228acff70a29143e7ce850e859b3e6c16643e99f320fa42ae8fa487d30fa47d846579eb219567a286539e6a194678f85cb9e12158629f8ef485933b1416442c39d860b0a15fcec1057d157e75e82b88a7f0b1c2af85611d7614fc76545618ac23b622afc55f1dcd08a67458228856f3a2415b42a59d0e0a922b1ce8305150b1e32782c70ac63a042e58e908ac7158c74f464f9cd6193672b85b59c8216b6715856f9c32153e70182bd9bde0abe0f78dda8543360413741ef8a8e07bc15e82af1b4635fc15041ef83de373a2a3cd69092734f46a9425799a2095a169cccf04ad0a76169829d0a9e414a14ec29d20b50b4e16984930a9e4142249c29d20b11026204901309264022204c409203914e629c90110926401a29cc4092035145628a900f0926401228ac4092031143e287855d1f51143e1f48fb4859b0b342ae8fa6859b0fa47d942cb859615747d142cb87d23eba164c2c9059614fc76942cb8ac23b82164c55f1ddd0b0e16182c90a7e3b42164c5611dbd0b0e2af8eec857f0afc161853f1d9d0b0e2b08edc857f157c77542b985720afc29f8ecc857f158476d42b98abe3ba2114c2290572172c74c42b98ac63a9a15bc2cd056e172c74b42b78ac63a92152c2cb054a172c74a42a58ac63a8a145c2c90516172c749428b8ac63a82138c271058608b46d382b884e307bc6e9426f84de0afc15b82a51b4909be0f78dd084af0a2c29c854704e2095c137856e88ef1dbc5d5433d9f2a3e4c5078bb0836728fc5d34093812a2ecc0d98093013611dc252876302d21d5a077c81d1042208c40f850f117606b4319894f09ba1452076cbaf174a00f407780ed067a2f8425145018002237447a8501175d0b7e5da859105bd12867b58f6d094216d22a0c00111d6230444e451795ea0e4a25ec5910b59050e0d984350292050a040c1b1012e0202167c00105aa10cc167436d8366064c0b18142801300245cc42b18546))) (q (ReplayFast.packedGroup 6 0x24ee01e81bc9263058c252492d968a17e2492c8c50c6d248657a8ae2923f0a8c322491d829e0702430c85b10c206fa0a7c14f08ee2eca48dcf071e4a3c9c48cc5bd1de6172a3e7cbaf007a141c19f41798c460fd40bc81ac842f1f3c10b8bac80d31844034860e85eb2ed410a82f480fb06f403e81be922f2e9c2f18c4d0bcd245605881aa922723bc3b14911831a06f2487c20f1ac91e4e35d8793111f18d4386482d8b8a1b223b1ca330d7e27da0f4cba902ba07c40f44757836e06b23aac7550eae20b23aacbb30eae3f7c35188b90ea90cf63ab833d111e3cac79e8f250ec508b64468ded17523764400822d1bea38223d8c7570f6124363ab87548d2f0cf434b42cb911e0cf416545158eae14521f4c33d07d1198644686608abf1ebc2af42bf8f5e0afa161c7af058519de3d7867684e322341384907911a08b20f7c257111a07ba115c88d04550b1e12b87af111a0b1c7ad428b911a1ebc12b828a8adf223412b856e8927095c3d7888d09250ae612b888d0f5e0ae479b453f84ae223429f441f911a095c20f42af911a095c15742a1911a095c150420f911a095c10742bd911a095c15e8e488cd3002c33446678016199a328c88d0f5e095c32846598eae1962204c7570811197e3ab865e8a731d5c29c455d8eae157234dc88f0d351a664478698859b0cf4166450f867a3e442874905911e3ef2480c88f1f7d09961328bb091ff1ae44ce89f691eb069c12a88f385d60eaa46bc193032e069a11cc1670471235613f8bf7050120ee2e48e271c6120de41d88370359234e46087e491a318ac63586268787262c4c681a881530eec05481aa856b3c6c15a8f1c87770eec1e18bbe919f0dbc5d548cd861e0c540d348cb975a16640b3823291931abc0d488a7151d230e0cc88bd853e09fa45ccfed1fde114c7ea8fd89167095c4468ded055d0d9e35383fb13fd0d961b28367177d22c65168a029157239c452ca0913f1184e3178613048522865d4829f02ce07aa44ec7cd0faa2eb410b829f0501226e3ab8fdf10561a8c32f855d101b0ea432d83db111516be31c8c630b5d1f7e43d87df101922661398ad6912f236446f81a88f9f1f3c5d5489595ea1db2449c8dd15b922465768ae08cc7229c234400b911a198c00588011bd5002e138800a911f3edc2278fb8911b367c4468d9f029e3682446cbb308ee36823abc7571751095e12b8ba48f5f1ebc5d8488ba0960a72444c6b90d0217b2443c4a5095203443a9485d831a2172442cbb10cd6279c267488395922b1c0d6452b8a56147c56d48798332066c56c46d983e21b62325c40507e50186030864b01e921de04e8687075d21ce5b58a63167121c60d98a2f07691c863908bb290df14ac28f8ae090db28cc5d34869974e219e35c86bd035121960d4841b0efa0cda431ca5716712176018802c821717bc08585e88df32ecc5d781ad0df222ac0bd862290a72ed45b685f2805f00bc022802c90a3147c27a484f83c2076c256400996ce002237bcbab103e1bda426cafd109711245d948499752059c4a989550b4a14ac0f14847975201445d4852902ce065c0f1484585d218a241fc0350059020e0458082907b209440748398c662e9a41ac4a5095a0b9404481aa8f1f2ebc181878e8ec73cec7a88f630ec51e363c686229067164c2ba483189ee2efa3b9c29f0ee520be5a28640905b3f7c351875510570f347f64829862a0c3c3df4827913e18da411cfd91fd108066ff82011c0120760ae84b90735206e3db81811033073c389481797562084335880e902b2eac432881d0ae5204e19b81a890233d2c7af8f74901f2eac31f8c590c81104e5d683030a42104a406c6810b5d083e6a8820e9017119c25642d3807e184212bc2d3007e095a404cefb1e1d1f0e6ff87c31c01200e0c087fc81e33f945648fe6808303c40208610900337fc0fc8e008fff3dac1e38f6c8ffb06ac36787fb806e1c4a3fbc4a9183e12b23fac2ab05891fce2cd85910be51fc67148e308bff257c2ff47598b121d623f7ca6d0fc91fb661084aa88a33dac2288f6c80132c4c00447eb95ea2b623f4cbab0eca2194271411d83da047423747e785d612923f2c8a30c6d1f8e2958ba88b0f161c25a84a88fbb0c7c18c81a68f7f084410981a68f7b253c63889508f7318cc4a747b78512060413d47b19faa0f3434e8fdd1fda1d523d7ceb704ca3ae23a9c4b50ea51ea64578a8e850f0a341438bbe8eb31d64160479d83660c743198ba68ec71a5435286971f161a6416687628eff20743bf415982b2138a3c7c1ad0a4a22a43c6cc430c3d1e2e3b48abb0bed1c7e5d6881f0e3d088e5d788af04451e2633281a88f0f0dbc30841339afa35ec099813903551e1617584268f070a9c29382a883ff07fc3054781835a0bf445c89c88eff208c5e047799ec63de2041c0830c2d1dd67bc8f8a8ee7066413b477180a21b723b7c8b912a91db62c48ad88ec71a747df87550ebf3f347ee8fec8eb7231c58889548eaf402c295900c8eab19642ae83a90cb60aac1ed82c48ea712cc5df4751917e229452c86368e9f20840d6474d854e2efa3a5c31f06320a622ffcbaf0c422bd42e9c5d318d617fa3a4c6650bd91d1e25985190959051623481450c09185630a82428e8b2ebc5768743915e0fd6301810f0c4505d65d8817505fa19ac1fa473b9766) (q (ReplayFast.packedGroup 6 0x274a1b5c56306d505960b2814287d329fc1f4888d0f5e095c2978f88854b29fc152455f94fe157a15bca7f056d19ce53f8672845329fc114428b94fe0a2a15cca7f05712c7610b829906762eaa58dc59901220eba3abc757035521364268513175d0b7616e86289633298c58bcb1115c12c3627d84f490db0ec41d781b305de2552028c5a500a221b44a74277853e09da03dc2ed097a01ec2524b078b86230a0bbc17702a606b24adc99112b5017e0b384b080b3016402f83aa960b0ed403383aa907316442cd85fc8ebf0c7441c86fa8d173bec78a85330cf23cf43458f4f0d1e3d8c34b8f790d3a28543af890c86772ed44c2833a960728cc35f8a0913f5222e7a58f650d2a1a5c34e86590752222c1ed865b0aba3fb47ee8975142a3de435285cf1ead1fc673084830ba21fc2580cbab0a4215ca48fc27b07f2247a57ec7ff08a2000c2464621975e0c0c29286210ba5132626484cb03552be635383fb13f226145d848c391862fbc3b947c59bfe1f147004af79e3625c478e4ad19cbe389c2b04ab79f863f224a6c4cb12992ad650488db14012ace2458fd495572eac33287db0bf12536264894c954f01ec2574aa5852617e2550c16712dd2a660cd83a4951b23945048648951705a41604a898fb21f6c0d44979880625e2541ca830581229647288a4950f1b141394a858f9a21ca541c1690efa2ea429484a484bf23bc12f4a8197520a7c0cc835a8edb2ed452b876c94ff39fc1498e7c845708ac6f68df494fb3ccc7988989176129ee5d58b430bf129de2fb8c8708d104b639687310359045e08b812d035129d61f983fd07ee2efa539c59306ad29c635b86bb035129ae0fb81f3177d0e9e52b83a716712986009800f0da6164c0b284a894bf2b846308ad694bb2eac5a287cd101d2936127852905da30c42534a4b853227ac30e4a499bb2151c7048e0b100237ac29a4a47818e0a241fcc3f904f5189e5d88a0f0c4d29165b885fa94872dac3e68b4310c5290645181010c6d28fe7ba8f770b9e3d5c3264a39930a2ec251bc3c313991db64c286f086d73c941b5891a8de32d04378467195de1db2336c6710cda394c72a8e4b1c7e305471e4a3197662d0c2344a2594122614501490191f22b6208dcbab1686046a378cbb50be231a42fa469b8d6e1aec1134699822204342f3413d975a1bc418e8303027a1dec3228aa315420e72287c50f0d350afe2878698854b0a9415f427184e23832115c22b1c1d1a6e480869a941b24047e742c987d23dc47c442c385861ebc1648f04940f0b0c780490585863bfa1f4c3e912090b367c682cc93e3035c50646c38d862e9a149c29317491b063608ba691932d04464484581ee281a00ac0151089273607389cc8e5f03a4536848f0e5e18da079c6a701e5234e4bf89f08fdf236446947ed83b607843f6884e8faf238c3f7479d881e1e723a8c8e30ea11c662cd87188e37171438d47378faa2ed43eb87c70e6d1ace3e986650d651ba64c186e88d6b0c5c35a45ab8b2616aa179c2f3176515f639e857c90cb03a4432499592ce128c4b8875689a73f947f384d3132923464688bb090bb030c42e47df8fbe2eb22e9c5d3175d10ce219838105d6147233ac0a1015e129a32ec7d30cea197435947058e0a2eba21ec9830879151e330854694470a8c43d83348b931f2c2e445af8b5e2eb2510c8f911ee06a250fc8af15da180a50ecb450be5286e05e8bbe94331f542f840f3941203cc5d74a17915e2eba50acf8b05990d265da8a6f0691281e5038bb2805b01440164a138a22176a079cba5006603ca422c6d31089214e5da897f168a1f3442949f392fe27ca506c0d9034d281e37287690c6127de3b082c08c032d4430049f3844e27c2419c215106527c65a287cd12b527b643281a881d703cc5f780ea93d710fc22081a693572eac4d585f8936326c45d945c98cca1722432c0e501c21f2443246978d2e1a624f4c03f01e927967798efa86fb0de41be8bbe93c70a841578417100237aa4eeca4f16221b824edcf7513b324147c383e8846f08dc5d649d790f6215a4eac021003e04cc5d248b997663f0c7e48fdf0d4619641d4888b07b6196c45c855c93a723bc51989f6939f2d3430047759ec61dd4166437d9e360df478e49cd892e272e453863686f33c7478d8379138b16f45d749c19e36309c78e46538ca60b2a4dfc9891761239e47b82728843239c21049bb9f8a3f222b5cbb50ad630ac2b8476f945a1dba4dccba7146617a24dbc79914ce2b5a4dac1c517b2070a39ec73d175526ce0c4818d034d26c63b58aef08d126ae63184cc82631d4c09881370919269605681aa93432eb471e85d11c8e39724cec55d0ebf24043af453b8a762ea24ccca33174d264e11388f70c6d263e25280a5095920c65d5881f101d17b64c78993035117264c986850bd913e627c88308907398c2e48e3d1c8d09fe13f8bef04ed12062408483075522964c288a4932f069c244802c932b131c5df48379ca620dc72a420d851206fa104c209041a2efa4bcc401177d25de7bc8fed1f163f74166897592023f324b9c85f15f218024b7c51f094925ae28f84ac92d31b1c36281a888ef2ecc23b85f692b72db459c414b8292052c318494992922eca4a6c883000606aa4a4c63118b618124a3c7e116d62ce24a2c9e70dca24fe00183c10355) (ReplayFast.packedGroup 6 0x9545a346f1976a295c378401586e200523aacfc31eae3d8c34a869717663d2c3528f5f142a3f0c3aa89751fca3f9c07888b9099624fc4ed4b3f87162cfa3e5c6650f95005616d8015034d30c67928bc6985f2ed45a287db0be130b601e820c984f1b0c45241b7836e04b21a5c34b0c19105e29a8416984700fc01e86029113073c0df47cb8f962222104cf6b1eda28f41e283bd04110c161b1830497f323745fc4c218ef62aec3b48b21903e1862345cf130cf20fac7798f571df61a2c7878f6b1eda0cf44f38f1b1e2619e41f58ef3175e3d5c77d868b1e1e1ffc590833c983f21342684c1d882e38ca60cc4170ac117667b58f6d0ffe1d5a1edc5d907b52da65b4863c982f16d42af85cb164618f23abc9e70ead30562b08b6488df2d042374b3d915e2cf2158cf0f067909be158826f0a6d30164ba9021180930467e48f5f13b5303e73882a4922b0ed4582891498170b9c1d54c099ec61a543528697142a1a744ba8c059fba3fb4600c55d10192a265da8a8906750d1e1a38bae97ff0b9c314408b8776022c1d94bd9949e22421eac3d5067d0d1e1a38bd906892fee4268ae0883f107c2af4bf9949e2c4444844d989b22eca5fac51f17512fce7f281411fcd2fc64b4825e8edf259c3b74bed9e9a3d7c7a18a3e97d71afc5198be097d30a3c0df49f78efa27da5f3ca7103522f6e31a82429243298c49049e38c8218fc14989e292431e544904b79915e2bb45ed462d8c5a2eca39dc21916f118b65a9873a85670acc3164be58eca15ca542cb4515092f8e1c183fb018e0fca5f0ca0911ca280a5efc1a90d071a0c3594bdd976622bc5768b5308d12f365e68bb297b71da45474bd78b9618f25eac8a31249277e06386c313a62e9a0eac9df03a92f463e487cb035128665d783fb067d124e5da8b451431092672982491ca9095e12b84931eae173c32948b7916e209a490c8dd1241133e45784ce979f0a8c13f44eb91de28cc4ff420b96a6082a26fc4df175113a65da85910db6139614c856889bf139c27284df09d213ac4284bcd8e8a1cea5bec035107e07440e046ab891e229c52c86aa96e3229c3554ab7849206aa3d8c4090bb21ec251ec7ff03560f067b583c11ed925c657688dd15c517ee51e85fa927f3dac7b687ff127e1142237c8af08dd1e764b8879c94ff28bc5014a7d8f9a2dac2f945ef8bde06b250dcf6b077a3db24f1c14f03851d7e181875e8dd32994374495192a231144aa496592ce06b2487c285052e09ea446cbb50aee1604323488b9e86095a3fac821103e1dfc4b281ac8f630ea41ed87f48cb7196c1ed40b5867e0d0c05a8a1a8f5f15dc2bc8bbe80b318a402c81a686430c84487468b94fa2df4345475596fa222a297cb7d141a1d543d88ab687d32dc419089e2859729f45b8832107d1095e53e832116e229fc16587af04ae22342978f8291732df445c4bcb96fa1d5244dcb7d11350cf653e8b7d067922ce5b8832111652f265be87b0921b2df4486463d94fa18f2346ca7d0d190fae53e83ea83df0c840f742c794fa0c845b88a7f058d15be1908b710add124e53e8b71064229fc24942b9864229f45b882b88a7f0c8429f441f86422dc420f42af86422dc415742a186420a82107c321041d105e5b88416857b2dc419082bc8cd32dc4334400b96e2002c7118e3a8ca329f45b8832114fe19421d4cb7d07510f6e5be83da978f29f479d4bc596e238825e1cb711c3d2ef653e8f3c977709cc5714bb9891e27322f7c8bb0df631144a8440d881a17ba5dbca3b174718d44a54ba1976a15dc2c18646973f11fc24286468e9f207c3a74b9d82921872393cbaf07f61c9a064cbb3176a15dc32380c908fd0a2e5b88a7d06420a2c31e8b7f057120365be865f101918c63df86e6828313240da8882824b04940a0846888ef053c3188c8908ed2e6e42681be92772bb45d7884d15de24ea5cccbb5130a1b22550c59915412e5e3f1851f15ad2e3e51988ef13f51b065b883210a7e200420b462f974e031c3608b8f176118563178614972b15842d6c5ad05492e4e5198ab4972300f45c44b8f946623bc06e4b8d909a2b625c5cbb5168628625c4c149170f14340de4b8595da295c56c46f390f61f1c379441980e201344d242a988320aa211dc461096102265d68167047501fe044807f03892e0e5d7850d0c192e065da898514392dfe4e08f0696fb40cc2cd90348ccf2dc47108666890739342414249904a09245d64b7b830e2ea25bcc14902c12dc670a82171c2d20ee5d68e3f1c9620ea3e9cbb50fa615a25b7c049035517d62e285f491e325d47ee48eb91d623c40d44b698b962d962da855e96c70ecc5f583b496c3394c1228e5496b7031c0c082891139230e2e388c28e6735f46bd87350e662f025acc1a90bda18da3dec48f0f792d5e487832186422e9a568ce331c8e2b425aaca0916a3040432449579466255a5a6c9051e252d2650a899c91d3238c47481a8968f069c59fc09707552cf65d98aed0c091f4e619849c8fa31f443e981a896772ec450481ec966f1a1c4e449318da60bb44984b358da60db2599c79905812446018891096632d143e687f28eaf0f044f08756965f00fc01e861e965b053c4d54b279e36128c78e4b259e5214cc78d8f1d15ee3bec4b38837054a39747384b239e362c864ca8f1c810f021c0d54b1f90ce)))) (q (q (ReplayFast.packedGroup 6 0x20fa044c29f0302300c5fb85b7019e2ebc219850d0b3205941408293050a0b2c1188089012e23340d3803516fa02d40a7824a864307440df424b84961332165cbb517561f342f988070c810a965d48ded10020a2a137c9a50769015e5d58029175a015c5da87cd11ca0cec1a48a6d188e2e9a0c6c289030210a43fe405d919a20fa02bc05717562eb40148a7d176a2cc45d7805d174a031c14483fb007a183c034876d176614345c18447009a06ac2148ba881a32ebc2868289187e2e44466405d975a2ed43e6833b069229b458f8ba680af00a45da8bad17562d143e6844f0be100a61b585c5005208545d286e7175100a61b585c517561f8c5d68bfb00522e9406382891752060413e87b7174e073c51987cb00ae0bbc175839d0af618d4018824d037e2ecc42688af092e31b202bc36b0b8a2fec0148ba5018e2ea43db828904fa0e0c5d58181043e073c02b85bd1e0e39a4713832114922f0c71889a11ce20a945d685d11c7a105c2b085b50abe3bf47878f25178e3d5c6ec890704562f1471a8e4b1cc239d415b8a071e263ca45de8f511ec61a94333866d04520b0c344868d0d2a07846f6890f1806354439685910fc63fd4213805d13ee2ecc126850b006e221c202848480bb16442138d65174e060440085c5070639a47ab8dd9204215b406b8ef10b9618f45f682cd0a1e14bc02e873d0162206c7a181b7059501761da83dd0dba13a202bc44f08621b4c5d9803115da22bc5a98c68805300a45d7836b17f60e0c3f18ba5018e0a241fd803d0c1e017410e821f031a233419a86db0f9e265c06881e100ad01762e28ba5018e0a2413e8ba880af023c137402988960dac22689f1175e2fec2e287e3174a0a241fd803d0c1e30f410f82991366233442e8ab70f9e169401480d103c214c402e8056987b1714225844d13e20a2413e8ba897f714a45d44b3b8f5e2ff21b5c36b17520a7c0c08215174e274c5d286c305120a021b5c36b141223943248ba693ef2394454ca5711210dae5d78ba5051200f41b58bb31752060438981cf13be0cd2345d0211e861a2a1b5cdd9120e08ac3338bc51c4e38d43368e6904522eac5d685d11c7a392c7308e75056e0b0c779890511523c1c7898679064229245e18e311c8e2c945de868d134239c41528efb1aa22ebc3968ba5007a23bc7c08f570fc63fd45d48ded082e20040c08561174e35942da87cb0abe0dac2e58bc705723d445f68f6313b21a543528a150a1e290c297902114ae277c57087b7109a27da521cba703020a2447787e31826277c4e982810d7a073c24b8bfb041906de6be8d7b036e04ca454c52917511cb639688a90b8a08545d286e7175122a645488e5141219245d348a98e5a08545d38ba5175e00f414487e311de277c4e986b90d7a106c5708ad7109a2dec61e81be903722a44f08b3a8e5b206c39685c5175a122c24a859117561f8c5d38a430a522ea2521c8dd175214642938181174a031c1448c510f6e1cfc5118217043a087c0e78739141228cc5218bb317fa09343d78031080a23d404e8c7c94872bb44578a4f18dd206e39685c5175e2e9401e8289018e2eb45d5881b018e171424a8ba903021edc0f08a4301ad206e5d9881b1751035e2e283830b2215a410e821f01ae233441f84e88e5b1cb45d34bfd97fa2eca641cf57127e0ad47bc8f25142a2f1c4ba8f4b18222f2a5fec47f17fa11e2513ca05144e2802396cbad174a321c64142b99de62ebc31e82b91e363c746be8d7b13aa1cb44ca4c8385122eac3e587e313a6277c47786bd0c92106c5048ad715c22ebc5bd884d007a320c13d4c8785122eac3e587e31826274c4ef88ef0d7a192420d8a0915ae2b845d78b7b109a00f41408c8393ee2ea2640c6350279142e285857907fa0a442ed46818d021aca5e6cbb316a62f3263ec3d70ebd187e45489590c3d1f963cc827311d21f9263dc7390e3e06b263cc5c50be22d145da4c4d95da22bc3b08a8e96ef31341034a7d976a2d1453e481996ee2dac63b424d8302093440c4c77976a0e0c3e94c758e9e1912639c5d11c7d31c65768a4f15bd31be6118c6d8e2631a45a98bb298d700140964c698e2607140a78468956f09fc19a80c3053109161228ab68e7705fc39d4537976a08542e287d280bb017429b481190222762633c0550c2131964778c3898c723bc61c4c5f918209ca62dcbaf174a00f44778b7b0f960a24139807d118203b44a84be983e62fa25f1c1cf05052cb61448b7b10822cb449d4a2b881e0c245f1426b8b4a09aa077c77f145603ba619c0c7007a1edc4fbc1cf041922260c0803d0512222413f447b8f9227da23ac47b186611d262cc9eb0a39259678d8f1d15ee25921b5cef306d62eba20bcdd9175237b4400841698af0a245c34c538912161248dcbc71382246a628c0c70b09312e7878c30988b113c62248a592d22292624c49715c127e650488e513f1311e519886714490f167b58f6d077b0ef41e28bbe85633c1c2de82b0970f00f45c3426f84de14c2243c13502611216243848509722452622c43111222eca0c6c18d0312095461b89b2988739d415b4c419fca13247f34757878e1d5a61fcbaf007a2862479c591034e0b6c4794c3d8502073c5d449a5960a013e02789a4987738245e1434b86960cfa61ccadb19122b5a06bc0d713e230de46686da968f) (q (ReplayFast.packedGroup 6 0x183c5a987e3004e2e9c3438a3b17521edc0c0827d039e0a8c10b821f043a26d437b88cd029e0d1c31f88ef0edd20b65d68a4716f623bc61c476f8ede0fe65d3812d0e9e18cc2f2421b818e2ebc1fd821a82132eac5d282890fc60e3c47789df18722dec13d83f9175a2e9c013825f0fc623bc61c810916f62ebc01e84911752125c43781cf0a2608321a8c74f0c7d04ee6be813b1af50d3e3558c6484370c241a3834f06a20fcc42e821a903716442b446559862013c57b85cb106e2d9228acbab1c4e174460a438f89ce0e3a1edcfcb1fb23fbc2ae840905760a741ed85151fd23fac1e68fc30ca91f5e77887488baf03d430788cf0bad1f3e52889468f971b6c60440b5816a2eca3d8cf651ef11e4e1778426885b0fdc21645fb96e617ea3a4c5630b7a30c239dc6c507211c765b9871c871f17141c78913174d1aae3cc86ab04e50e3e01385c5145a23bc12f8a010d862e945048289175e00f45d48181174e0cd435c81cf14860e3a39bcfe5129a3f9a397cb6d10c51a8e50688b91fba0f347f686a31801004e009800f12611cb600b801314951cae10e801316691c9607180e9146d1b7e47080e9148119ce07180e713250b0e33982c2845308a416146778ce619da1d4c2290ced0aee1d482ba85570ea4155468d977a1a3236dcbbd1ea1199e5de8f4e84e309c45e2422b84562f1215bce77056d174e7058bc286df2eac30b836f105e2ec22dac8db188d16c640789e288df11bc5d8455f96222482298c97d16e1142e07c884489d3038c4e644cd81ce1cba251c42f030a13f44284491930e1f2a242c4410e7511ee2d8850a88ef295423d447588ee2eca1f8c8df0f250f7e4c587d682a3053c0a843d597da2ec208bc109022d0f3e23a8bb287232824458438f8e262eca0ddcd7d1af631ac09940ed97062ebc1ba850d00d203b4367814d0375082e1058baa86d71a143a4434b830605fc0d3434991de2b5a1a2c7c710ad0c8672e85ac82fb05f456842f797662bb445784688597282451789fc850b28b43ad423587de0f52116ca2f17c1086e1c8838f136615ea10ccf431021074650488e5140107062ae85150f6105865278bb282970c1c5ff402991ba09cc5f389090a55009e014802717d62e9a024c049187102f622c8461015f070c5e981c0810b08b45e1406d807e174a028ca491785013e7938bc680932bb43cc879b11d23122014c029004e2eac0a58baf0052009c5d587e300922ecc044850d174a30fc47d80af175e01245d9850d00522e941fd803d0c1a02f41a58c3f062a23ec5d580270112111c21983830b221f8c5bd8ba918062e9c0b0873b018223340d88097043609cc04186170946254443682ef118202dc02784a9168e014403681c1123a11841ec87c7010a2e7a0b0c02717562ebc0248bb30a1a2e9401e802907f60d2c5d68089088e16443f18ba9175e143461f803d07f60fbc62d828900d210a440140af95ae2eac0578bad0e362ea20a5cbb509262d143ea87f3175e295c5d9850d174a0fec01e834b089e111c3f18baf0a1a2e9461f831511f60fec01e860d018e0a2401a80ed0c22183c46682550832014c436411b974a00f408d40af975e2ecc2868c3f062a23ec1fd803d0696111c3f180c7015e2e9a08dc2890c1d02be3e38baf08660e0c2c8887b175202bc42b85c505321a6c3e940af975e14343068293092201a4076804d12a206ac554842880931f8c0248c6280db025c10d83af05ee08d40e780cd037e0a4436f405187060a4c24888610c2201a403e84190d9e0ebc057805314c22332024c0290596009c5d481d118062e9c3cd8b7b17562e945d7803d050a0fec1c185910fc623bc190804907be0f7461f8347109a2b842278a57092e1b6c32e86d7107e0784028872b13290126477832117522e9c3cd8b7b175e00f41fd83830b222eac0248a57092e06c4036865d013a0eac05182ef12a20a2403489950d9e0d140e283ed00ee2332024c8ef06422ea43cd8b7b175e00f41fd8bab16a60e0c2c88ae1109a30fc30683ed062a0c3c08d82930922218403e804905260fbc1ee849100d210640d580a116c5046e1a488a7139a10f41778b05167e2d1c369821902c201dc0a58a610e6e053c08d894c86932ea413981b100da0a7c466809d043208c2190c3830e4a0fc406283ef187e1b6c42686d714ae2b82165cbad03a32e945d780270fc6318c5d48b7b11de00f401483fb17562d4c4ef828910821e1c4d58b2d029e2b840e2844f14ae074406b42858a522ea2128c5c51455092e3cd8bb904e508965da8227092504864ba8bc8816b1d4c59d4089889e10c424940578366037201ac28903122e42014c02712262e9a013c057174a04840138a4703022ea2013cba50242031c01a828900ae16640148bb517561f8c0448bb31752060414f889d11aa31e41098211089e298c2148027044a1efc47a8255016908960c08ba5018e0a24018871303a21b3c42e83cf00d105f66398e5c824300d45468ba6806b2e941448057175600a45da8b45175e00f45d481810242031c1fd8b5b148e1e1c4168035176504860c08ba505122ed41a489df113a0cec5368b1f174d033e09089bc804f2ea404882250d9e05f438981e7004e06aa05ac2eb07b218a2044c349176a295c4488c2f11d100d65fb8baf086614340c08089105209443df80350642) (ReplayFast.packedGroup 6 0x13c7e1852911de3c1c7c08bb5182640847ab84e71fea1b6c7b186950d4a1a5c50a8975117227641ea82b90db63e0481084e71fea2f647ea8f430ea90ae677985cb0c7a3c6c78e8af706fe2fcc3e58fd5149e2b8442680f11749013e6188919009d097e5d68bab175203644c28bb518262ecc28688ef01e22e920f0c5bd1de503c60c08289185a2e9c0e78a3313e20a0206cc4e7071e214c01340d78ba22d9202cce69175220046ec8b570a8e30ec5d68e3d120e08ac71b8e4b0fe2310c12f8987082e2b446078a07130a2ed44bd8f5718fe26244fb8ff5001619b416185151dfa14cc78a86790d1a14a447780591752097c477898513ee03645d28bb5030209ec3db884d03c22b8422780d681b339a45d488011bb22d5c2a38c3b1c7a097c20b8ad1181e145477e85291e0e3c3c5d68907045638dc72587f11886281c299800b0cda0b0c78a86790d1a37b44c2902112f63d5c4c489f71fea3e0406c8f811cd22ea44008dd916ae151c61d8e3d04be105c5688c0f0a2a3bf42948f071e1e25ec4c28bad120e08ac71b8e4b0fe2310c5038533001619b41618f150cf21a348108f57131227dc7fa85bd18621b6c7b186950d4a2854287833d01e226145da859113120604218864708e2315c5d240f19f8603c44778bd881e33f541588fe51fce03c42658f431905036677985cb009e1b6c7b186950d4a285428780d905722ed42c881810862191c2388c5717490ae67e1897517963f244ec83d5175617447138e69100237645d38d650572354206ccf570d4a28548108bb517663f1419e84310a1a25d478d8f1d1e86111c5e5837f1e9628f46084059975e3bc43a487f50db60f547b186950d4a0b3428782fd188a234c5da85910ad2087432389d91f02149c28c90211eae06045d98fc50af225d47a18bc90c9a127c1648f6b1eda0ef448783ef01b20f8402c42fd930a40842978a0d05fa26ec5e548d395da22bc44886030206125a1e7cbb30a1a09ec5d2433d98623d5c3528a15176a16445d5902117663f141e684310a1a1f4c4ba833d1e86111c484821717962acc6418f4b1f920f3c40f8f5f13b2053c7ba89990c7d0bf65d788e5175631fc5278b530e8a2bb44578603020604043e48123189a2ae4372874f0cd618fa12fc9f7004e28b44778bad12ee2ecc5d5885308620bf45d78a0904be234c49882170d3124c64fb80270b9e39a45d488011bb22d5c2a38c3b175a38f4483822b1c6e392c3f88c431756389c71889a1181e281c2948f071e26391c17e8ef1164a2ebc2de8efb1e1e30c436d89771f8a2ecc4778a2d1412234c33d8f7904be3d0c8108ff512622e943dbc0c70f6d24c673488011bb2151c61d8bad1c7a241c1158e371c961fc46218bab1c4e38c44d08c0f140e002c33682c31e0e3c4c33c8e47164a1a342de8efb1e1e30c436d8691057e3d2c15184170a2a1fd43278f75059a25d45e48b750e3e278a469c8d313fa280a12fc9f7004e173c7348ba9100237645ab854718762eb471e8907045638dc72587f118862eac7138e311342303c503800b0cda0b0c2948f071e2619e472382fd1de22c943468baf0b7a3bec7878c310db61a444bb8fc51fea3e0412f8697204219ec7bc8a1512ea2f2c7e489d91eea3d0c20b8f4b0c9e14543fa42fd97522eb44bb8bb30a1a0bf413d8ba485fb2eb44bb8bb30a1a27dc0138ba91fea026410b8889174909ee0c08c3281332d5c20b8ba51cd22ea44008dd916ae151c61d8bad1c7a241c1158e371c961fc46218bab1c4e38c44d08c0f140e002c33682c30a523c1c78986790a2a3bf4299868d04be40847c08977176614344298431145a23bc2e7852703020a24616803d03e6073c5008ab704f6282435386c31de60cfc17e8099126222345cf857906f9097e469825f13fb29b4537886893ef147c5d449f18d8603724f1c75f0e722e9a48ec713123a2a924e6c5c3130a2ed24d5ca170c052696457892292c70c645ff492b975e236c49586228feb3c1c2de8bd68b63258c3fa44d99eda24fc10489a3103e16c226bc44f09b10fde1fb8752824b085c3e9849d0ad22ecc39e844f115e2bb409284d69333268c7b6499580a6184226cc43109b1264e71889a089af23a426b497782121db2498cfc517663bec7878c310db61a4434b8bc912ea28547bc8f651e9a18f428a85ca8cf73d947a18f4a8a2b38f428a8bac857719ec1f1429d85760a72492c8e515b508b635f822c91eb0c8c47a490d8d3a3d2c4868f6512ed248610b87d50ad11fee51e82090ff5242639e8b45173d23d614c8c5082f30adc161411d823a05e40f648e1946621ec39c86fa882b1afc20a46fb86061bec319831c91bf3dd4166418f831e291a45eca071e2522c651a8a44910f313c1f147cf96821f3a436c6c310d911a63b0846890db26644ff410997ea0422430c7c710bb1d3c2b94351800a0d422a7c54f02f9211645389248e4f2ebc1898726858b1f1c3a787f885570aac162483f9342303a417cd7d025a35ea298ca590a6120b6107853490373c4c3b7cf290ccd1a661c1881a85fb2e9c5d6868716ea231c3ad820713921a6417e434f830222f210dc03d07f61842084c02702121f8c46e889114b61d4443483908213042401387e3069e2eac3418ba682132e943f1838f021220b41c78ba50212086c5d7803d17560a2406383fb0f0e))) (q (q (ReplayFast.packedGroup 6 0x11ec43d8ba91306261c35f88b113de09cc2ee80c70512060421b892508361b640648af1035e1854640851b0a5a103c4b1829910320a0c63d81dd052e00145ce8a751006069c1aa808a846b26344c5827307a907565d6887b1306261c63f86bf1162239413985dd13f6249420d8a2915e22b9c30a8bab0efe1f1c42b885917822d2c5af864518f62a4c0ea40ed97ea009c51688ef174a09ec5d7803d067a1f8c5d68ba9003601545fa8027021214a4293827b05722e945d7803d17561f1c5d98b4512b629b45378bf112d20fec11a836b13e60a2407687bd05610ae65d98ba7174a2ebc01e88ef08621054489818105121a9c23d823507ca06fc307860d111a0ae219ecc3f067e1a9c50042b9817629aa158c635174d09ee3f1801b17d62e9a12fc289185a087c2448be281e3236c5d687c711c1026646e8bae80ab2eb45d5852f0a3e2ea2027c0550505006e5d4851f1fea013c5d68bab0036036404c85c511de26144bd8c3920423d5c0788ba90132013c00d851f0b8a23bc61c825e81e32ebc77880f081332eb45d58ba90a3e14ba00dce69175a2eac2e88e3d1bb2241c1158e271c6a392c7308c43175220045ab8547187638c44d08c0f140e002c33782c30a523c1c78986791c8e147c293804f030223bc297809912f63d5c00d82b11752147c477804f079e006c7ea8ba90a3e02644bd898511de013c7c08c3904f50ac65d78ef10b7a3bec5928f0f0d1a30c436d8f630d2a1a9461c8125975e16f47838ef11df63c3c6188989130a25ec2c884d70c8e1cf44c381251eae40844778bab1fea2ecc7e28579057e3d0c5e48f4b12ea3d7c56d82cd109a3dd422384d884f73d5c8108e69175a2eac2e88e3d1bb2241c1158e271c6a392c7308c43175220045ab8547187638c44d08c0f140e002c33782c30a523c1c78986790a3e3fd45d98fc5079a1a2c7a183eb05623bf420b851480372ea428f809912f626148108987009e006c5d4851f11de013c13d83cf1f0109ee5d68ba90a3e2eac2978099130a25ec4c385291cd2174471e8dd9120e08ac7138e351c963984621880116ae151c61d8e311342303c503800b0cde0b0c7838f130cf2391c027827b013226145d68ba90a3e2eac4c4897b1eae39a42e88e3d1bb2241c1158e271c6a392c7308c4310022d5c2a38c3b1c6226846078a07001619bc16185291e0e3c4c33c8ff5009e31c42de8fc51e521a347a186671ec61a5434b833d1e1e3bf420b851484f73bcc77d8b251e1e1a3424f89890b2212543238f571752147c7fa852703022eb45d98fc5174215e42868f430cce3d8c34a8697067a0de4535827a80372ebc6388bb305723e0400d8ba4857339a45d68bab0ba238f46ec89070456389c71a8e4b1cc2310c4008b570a8e30ec71889a1181e281c005866f058614a47838f130cf2391c7788b250d1a147c5d78c711f8a3bec7ab8ff50572105c28a43cf98720f3a13dcc2d174902665d68ba90a3e2eac29785291cd2174471e8dd9120e08ac7138e351c963984621880116ae151c61d8e311342303c503800b0cde0b0c7838f130cf2391c7fa804f0212009c5d98fc50b9e02645d78ef10b7a3bec5928f0f0d1a30c436d86910b962ea42948e3d1c4e20046ec8b570a8e30ec7188e471cd22eac5d685d1120e08ac71a8e4b1cc2310c4d08c0f140e3c1c78980991de22c945d785bd1df63c3c61886db1412147c2978109176610c40138a2d0b9e23bc0c0848b16ea231c3ad8bfd12960434290873d02ea14cc7a1877b204219ec7bc863d04f62e9231ec0270b9e2eb45d585d11c7a3764483822b1c4e38d47258e6118862ea44008547187638c44d08c0f140e002c33782c31e0e3c4c33c8e47164a1a342de8efb1e1e30c436d86910a5e04247e282bf1e963fd47c08a1512ea2f2c7e489d91eea193c3fa84170a29172e2e588ef15ae29b453785b5174d172e810867b1ef23d0c15f8f4b179225d41668f750c9e1fd420b851484f70a2462880c7042e247a04ccbad1752147c5d5852f02122ecc286809904f62e9204ccba5175a2ea428f8bab0a5e04245d9850d004e3fd44448217013114ce3e688728a5f2ed44298985004d132e2058a6a81e339a44008dd916ae151c61d8bad1c7a241c1158e371c961fc46218bab1c4e38c44d08c0f140e3bec299800b0cda0b0c78a86790d1a105c28a874901e1127e23b8a2118710f5659585dc803723bc5d3818113ea31443db8ad7049a106c01f8bda8033006c00c401d864a23d200cc019003a1ff21c7cf290d190dfe7a1864c85fb237445442b9975e3bc43a487f50db60f547b189d90d2a1a947e48697142a25d45e540d7976a10c42c8837680b32eac2b780d6809f013c5d78a0911ca3bc402c84e71fea39a45d488011c7a2eb46ec89070456002c5d58e270ba2036471a866f12f6261c4c28e4b07523d5c5da90211cc237b42e28b57188637d420b890518762b4428a8c0f1dfa14cc78a87490cf21a3446980f18db63d8c35286951f0228542878bb31f8a25d444d8fc913b20f5429487f4809f01645d68bab01b226145da85c51cd22eb45d585d11c7a3764483822b1c4e38d47258e6118862ea4400805901b237b46fa8c3b1c6226846078a07130a2ed45ab84170a2a3bf4299800b0cde0b0c78a86790d1a304c4bd825f0a523c1c4778f0f009e14340788ba4809f) (ReplayFast.packedGroup 6 0x2e9a373c31f0ee104264c581088bf722042fd468393021a0a36fc00f0e5519ce07186de8157266c339401f8046007c05546d7919e2d143e6883c884700f436843b78f3609cc3cc8101139500960128ba907da1b9c5d243a785ca129c05883b6862b298c5d98b8517b22d043cd8755152a2a5c39283a681372c2438b40958f0a069a012c3ed07de23ec04a8025062a2ebc0d78ba71262256c5d8409587da0f943df809b05ea1efc1878baf07da0fbc04a86d7000229bc5d385b5176102563df830f175e108c5d4809501360d5c00088fb15ae29bc5d385b51761258e03486ce92b72e9c35f8a33144a08545da4931975228cc10b83a5176a2eac5d8833b144a1ae4113477382022faa090cbb31f8a048236bcba9042e1b5c54c8bab06762ec21abc7e3162216641ab46d7974e1afc51987cf1761108e5d483ed07de0c8c1928773064a0c8c1f683e508462ed422186d68ee71efc3b9492d962225c2492c5990851108e47d8313175e2ec44c28a09082a2e9a1cfc39f08460c723ebca571715121e3eb8bae85bb085c2cd8b290ad1021e0f58919010d063e16882dc80eb171c0c7406780ea019c11943f98faa2d0c2fe4131903e0fe2069c131090e04bc246408f81a6023c09847598eee1d62116c97b045922e653188b8923307ac01581e2921f1afc51980dc8f7b1ef456d43cf879e242660381e491eb2bb401e8bae859f0bac16748e189fe30b23a4cb410e91234e43d8b15116123263b58b430c0d0ba617482ce8a6f2ed41c185368fd71e543f548b9962223bc52f484b95fe212a454caa70949222625d88c890e7166c5b6856890c30bbc46383ae908b0d6c0f5802b10690b8e17181aa82fb05f460748239eee276240dc8eb0ec5206654782ef0976109a406c92d175514f629e8baa8fef1dac518453d8faa216c29e42bd83e207d436782e505791fd65d6887b0b5d1fbe0aa81508f9f236c51247cb871a1ef66458ad88c432ebc46d862080e301c403183b08f4328845a8442b851210aa016c8d700590dae3308ba91bda37d41b5479f9c6220ec72687f08e1b28b447788c7129511260d488670e19070e2248af503851e362478be68f13103c3adc2ed16091d5659e8bb28d5b2e945d7803d00d21ab215ec915084d05f65ab86611bea30ec71982bd02fa2eaa222c2eb088a2a823a6c55d10191d265da89850be11d0e5778ad88e77233c468472d83ea20d237ec0830d9d1bbe0fa803718d11b663b087888d5f3bc43fa46a3937e26142c886468d2b113c21882f68d172ec44c386fc8403110c4b740ab9bfe38045d48201015519ee389807d16dd184e2868613175d18f62db85bf177d184e46e844909fa2c622f3cbab168618fa2f2cfd50d45172e50589ce8b9323a427481a88b5b1e843cf86028b3f1afc1a242e3891a0b8c2574593976a2d042c9439191b60e422c7cbad02ce163a2c9c6af0be116364bd8a7e879f0a8c1e7434590f60d122c5c6bf0de5153e04b82388a6726143e74297852e1d32297c8750b3d146e52988448a2b1d0c5d744e78d0e2eb226cc76510c1135e5da87d5067503665da87d5168a036202fc59900bd131e2f38c550bc9017e176805e8983059c4b541fb8332171c27a40ab83f606aa04fc0ab013d127e0cc85c710a1125626384c1177d027e04f84a682af2ed43ea8a1c828f051c0ab872c89170bbc31b4477946623ac06e444783560b640258360886f1b142e443e99faa0f3441142f185e22f7a0b6c19d02d90f563c68bae879f05a40f1436b900230ea03dc59100f50d5636386c512d204045108636867b184c0d442c591de277213dc58d177d08e65d6859302ce08c20eecbad0b2608e20cac4ff0b15004e2c8801282df057425c87f682db06540d3416195da293c5dd415b9c4e38c42a78baa821329a43f740d98be632342f8409982de05b4570408b9cba0ada00dc8ef00350156426850d02c22b8200dc08b00aa1f8c00d84e703ba0262064cc37034d02665d28099175e2ecc286805501920fb461f40c98116032204cc09900aa17143f1801b16062e9a04cc08b130a2ed2045c055175a03645d5405580aa022c13d815b12f604245d9850d0131056e5d4852904f625ec0ad42b9920a206a0adc7e300362fd4045884d04f601540848bb30a1a2ebc5708a2d17d628244928ba50e761e6c13988bf02b60dcc1ce83f5184609a4159826a84f723bc13d42b184e611dc0d4427b97ea009c04587e3003609ec5d7850d03ba2eca13dc08b0fc6006c5fa8027109a2b840b7825f930e09cc492423581ee1da416240ed95da2374570408b974a1f8c00d8bf501da022c0eec983130e09cc63141d5807a0fec30741258dde2eb2045c08b11de2e9c07687e3003631fc35f8a3303aa27ea045c7e300362fd45d38ba90a5207744008dd91aca083c2a38c3b175a38f4483822b1c6e392c3f8800b0cda01545d58e271c62268415b82c31e0e16f43448bb3086203b44c48235173e3d0c1f5888d0a32149c2bc813b088e17444bd8983130e3d5c0458273018e0a240c086991aa21fec10e821f07d21a3c2b085ad140e3c4c79486671ec63de409288cd007a0fec0df864b14d5077646e8b0283ab2ebc61f830f007a2ea402a8bb3051206045c4825f01a103263f1801b174e31fc35f8b8e81170154076898917ea23943f1801b175a1f1c11a8bb303aa)) (q (ReplayFast.packedGroup 6 0x1f143c747b38bbe053436844238526053c3d9842291ef2b4c47b48ff97520a7c10a819911fd133e5a984ce8e4f0994457872693ff1afc3e7449b8b22126a42cc383033d13962728bb489331f1c42c8498821b04344a549fb976a089c19d49e3975a1f1c43d87389237246c61849d1828a04724e7c0af17490a4620182911425136e52784da928b2dd459b45c18626170427a490985de230455044a9976a135c6468b8082bf057c25c84a882cb1efc0b281a691ff2ea45d6851f00c91b5e04b86d70479239e3f1851f1871055e5da897f02ad231648481e290fb23bc58b4837943e2eba0bbc17709a109de46b82768b9b2eb42218064873b038c06f85cc86bf16941af839c8a5f2eb438b887d0a5d1c763bf88e70e3919f651988fe802f2ecc7b58f6d0ffe28f44a28003106d004600b8011176a112c16f40a5918a2d62032cba90b5629cc05280648cf319e433e8b7f1e2526f6713879e935728cc46088eb129526360d382db181514d65ab853491d32d5c028841711d1187e30f8bae92ab116c23280ae929339a44ff8c0e924f37d461d48f993fe0ada304c609176523a65d58e2702b608544f14629862218a2473c87d0efd07ae48c883503d520ce4c483830c91177e30780a70bbd0d3e10a834e892b2efc24a837a8cf710c441943fd94ee2eca1fbc3fd07ed158e30780690cf507b65d8897b03d9004e294801287a7158c1e948c39c96398243acabf15862f02422c4970e85195678385bd18950f4e1e98654893321d442b403b83ea00ec24c48378ffe0f042ec86cf007626d40df814f183d1fa658888ef15c11f7e4728bd882c323940b047db97662d043aa418b83162ed2117c59b02d208bc3ef45fd87060e1c3788bb08473166c2ca85fc83bb053c36840878c662632032cbad02ce24640ee823900ca021a3ecc03b03ea06fa302c4751292181442686d0821b04344aa47b597561f542714793889e13845c645cd84e6173231cc5a50fc6078a304c60518ba18222fac8e515da1ef22f2c9cf1769173658883488a9f23bc4ad452396c2173441b4445888a2ec2277c4fb10a106f627d852309e9010e02187b50379137e27d84df09e911165d280c7174e1086477890e848723e412143ff8a1e17921bac96106ea2eba106c1ab0d9e00dc10643e792a60c743c941118232178c08881ac83cb153c5d641a183ca06840f14283851a0a0a1e9cb7f18610d5e1e986a70c910bfe78782dd9862239c78e424984922742169c8fb06261d8a0b6cba902ce147c222809102da21120d2c867084227ea0d1c9eb034e0b6c16a8bfe833f164417f419197520bac1ab418b8b220f9a0a9c3e305ba18e2067c985175e22bc06787db0fb223a40c88baf019e1f543ed87d916861dac4c288af14ae2a3c10b87cd175a054c5d2818b175106460e889771412186c1ea89270b91062e3ea87db0fb223a43e68bad042e230c5c2417b812e163a0a9cbaf115e2e944748a5705ee1e5c0ef85c917520bbc14f827f02f6230c2fa8a5f0b362a6c3f184bb02a505ee5d781d11412249c1ea415382ce129a067cbaf11ca2ebc5048b43130a2ebc5d289bd034a22bc3b58a57151e1d144d583d502f6062c0a981ad0cd6033a0c5c8af16861dac52b8a8f130a068c4678ba5033e0b4c0c5819107fe0742169c4ef05a5067e5a181d9115e1dac52b8a8f02f626140d1866b035a2b0c0cf8bc11686295c3b588af151e05ec3f481ac834b295c59c85f116ce06945d688910dc22b8c2e18a99175126f60638c268347067c4de87f9034606441964a1782c60e6a4e8c5d1106e2eb40018b6103551fd63fa8bcf0b5d27263b28b20907b299441e467f8cfe27444e445ef8e721c7c20985ee93af2eb4078887b0e3d00b606180330059018e031806f04651f863f089d68aeb0a642ba48f791ee23e45444a0383be1e545d4829f0501177e03485df0e0927fe10a89939756389c4c945db851a176a4fec1a9117e2d624e7ca57139d27de0c08c2c810f021c0ae81aa93e325ec0e849ef843a2e724f1cbad1c7a17445ca49cf96861dc221dc49712e10c8e192832308761ac24e5cb0b16261dfa21dc163087526ee18981fa9343072441a499b800a1b3a4c5c98b1769266627f82fb0ecd264635f8ba6931b257c18e498b8886170c191832505321a6221dc1a708762e720e3c1f1029a071a2c9cbb5130a164a3dcc95f0f7125de5d78a09135525ae4d98584874b235c1d2401f803e0ad2273cba705460a7c27385e892b7298c498cb1115ad23b607180df14c62c4444c47f78fee2eca473cc310caa259c78d453191da14c2464c2270fd51f3e51987ce83d316940f4427b8b0609ea458c14d03e202ba3c6cbb50786124a3b3c18510a103e607d80f9105e2e9a3acc76715922a3a224ca9b152a0e721aec1b306ba0e72138c2711bfe08ac4838dd9181a3802134cba5007e09a21dbc8e7076d0abe210844881930954064425f84e61e32072c0e50eb100b6008802c82fb0abc0be40998132097a11ac0fd04691cbe4c8872e910f2d4c5bc439191922eca02fc52900bd07564bd8390828f07545d2400f801e051a0cac30b0329015627f80548437086c5d2487f90fe22c23c5c78b17651a6634c8bb490db031c436483d92fa2f523b8cbb50bfa32142f842e9860e0ba2395c38b043e02fc0414717975a221c32244c7898e) (ReplayFast.packedGroup 6 0xdea462c8dd170922ce3ca8af515b5182655d8608859b2bb424b8ad882433d2c7bc8f5f057e3dd4166812085c705bc17148a59de622922afcefb0abd174e58885d2914b007c17f87c31831007e7798baf1e1e0bfc618801f18310bc631a82f09143166451845a18e16069c2d081490c39225e02c8c3113aa1faa42cc985150920f62c884310c8d157e26b855e90772ed41e180d890372c2c5748ada8ecb164421984e48e1b40845098f430abd11a658889b686bb2ecc5a989870202125c2344325976a29441ae422185f613d2050c41901420c920eecbab16a6088440781dd0c7d0e4e286884d07262eba1dfca51077d1bf64c28b388d1b3dac7b687ff015a279c4f0868c849309245b443ff9ef63dd416482cd07fd137e460810c87bf2c4438643b3886210a21d6c79915b10e5e0fa804b00e506f621c81bc864b0eb461583b2850716cc141431396a62ec2180c0e90b220e0c1898baf11b2110c2e18001175210a4192873d0aa22eac5d88ba511460f7c17788b5121225bc2138bad02c61f3406083010946061419186fd01790c065d58baf15ea205c18081ad0e9e1d942b9829310b609f2192c0011752170c42c84a3064a0a62189c5c3062613ec2218ba903322142074c0e9175e04245d840e981d22ea41cb8bb30b860c4c21c819909bd0e5e21e8bb081d32ea441d80e9053e170c0cc821504fe2e92074c0e901c60e5c073881b174d20ee5d68bb106d62eaa0cec317033a105a3fbc2fb082d1fc64c489850ad11f163e28bb08957129c61a84aa8dc72c3c5224643944a2e9231dc6e317690f3e31d83cf0c85170627f85c08eb716443ad47eb964e2712291c38f0fc2148a33ec3fb0cf9157e3b7855f0fc32dfc78747d78e862eca2d4c02d034d0d8e5d783630b510d0e5d7836506851ea65da85950a6d13ce200806889e313c418884f3159a1ea418b8b1d0e922e944ef85848f530c4c567890f174d1d264c289bf03151cc650783fb0c9100ae5d48199114200ac54046f5927224d431145d3891e297a217c42f0ba637b429a46f3918a2ea236dc14f06621b42360cc191bda20b235bc50d12391a361248c1683bb0a4c0ee449d8e7a2d0c24e467d80721c1233cc8011875199e4008c188cc32bec3d443bf968226144a343b98d9e0ee41df8a6a81bf037c4758ba28b6316c43a745cd915e2824311447d912e1bd223cc47d183611e202dc05b18cd083e10785d31bda20b22b0c00b090619b44618a4883df28fc0f7455f9e56199a2a3cf2b0db5148e795868c8a373ca436d44ef940e19e226bca071e29133e4828678845708ac71a4483845638da005c22b001511064598560885f2d5c2a3441d96ae1982107c20f0a8d01960328bac841b0604106416d812e05b2191c185064505964d98164861703a44d541bd861606f220bc42f09dd103647589fc83470dc40d1401d984a00721fcc8ff17590e362678bb086d72614542435f8e922ed2021c14f00850d761fc8bb4861b2d3c4b942b7888227ba138ca4f125900b6186802c81cb03a407242298fae2ed20a1c17f028503ae0758ba4841310345d342058fc60d7a0fdc8e3107905e63f1835c82b725f428d400f8326003a028c1fb16ae198411580511456105c241815b02f107ee5d38ba9010a2ed45208ef30d7e07ec37988e50f2a2bd414f82150302111436585c3071a1f2c3f587e3089e01920fdcba70b162eb209cc8db1412040420a40859bda09c404282051c7a2eb45ab836b0fe2264c0bc408582722ea4042851f14ae2ecc27d8a6f14da113c5208ef3041208a418981fa845322945d84209810a29bc09c8ad515a629b45208ef31502294c52585a5083a19f41574085810a08243ca8e691bda09c45ab836b145638dc1148c431c4e1e7a104c2b71cd237b413882090452389c6218e350f3e2d5c1b5441d80ea04e215bca411de604e40428b5715ea239457187e3056e135c5d842b7975206646f6827106d638dc51582b7053e08545d3858b0abe173215bc8c3132605e2042cded04e2021471b8a2b056e02140ad841716ad0ade0bc8e270f3d04e66f6827116ae0dac5158a771bda09c45ab836b145629f452a8a411de62bd43ca841d10b61f546a88ded17522e9c6b286c11afa35ec4ea803d051206043988139056e1f8435d869b14e2148c07288fd0376071c3fb45238f2a232435b87e0856f37b41388b5706d628ac5d68e3f1076148c16182b71cba391c7138e3094fb120c161815b056d29de20b84830586056c15b4a69878631e2530c69b0fc129566f6827116ae0dac71b8a2b1cd208a46218e270f3d294e6f68271010a38dc5158e690452310c713879e949739a46f682711ace0824107822906d6310c71b8e270f3d292662182289487239456c483b9c6e20ea520ca411bda09c2520c00b1c4e38d433686770f3e2d5c1b54a3f841e1982241ce371c66120a51bca570b4528c60b38a4c91872eb471e85d1118516a616b85a89457002c71b866c838f14340e347f19c6e392c3f84209801619b47138e34840b38f45d6800b0cde19b42e88e291c69080e1048203040a0f1233ac675013e1832514c1c9073517be5bb85ee8287058c0a14a258512086a357c6af175d287e7838f0f123528766be87351af5284e7e286910d2e1dd409043cf97520a8c0b483ce8e031c0437f894a8f8b193c51f478f8f86))))) (q (q (q (ReplayFast.packedGroup 6 0x57c2d584b507590d9e1448366875b29ac391436f85d6140400081911131057e3f1802715ae133413940ad86de185c149873b175e14340af40a3884205ec4ff80a3015908d621a8a16845f2074144818100322eb443d848d031a0e6c2cd822f046a18540d442fd886212f211ac81d0512060400c8bad091a200c1cd800502d231d210dca570faa0cea104cb6506a9071e5d88ba7175a162c5d68ba7084205ec05189ff015b2ecc5d28289030218bc43d87d5175e0fec01e821b028e071c1ba8b910a1a2e1c3c385df000a0b5c466814f0c1a0e1402984d5101a02b440f8843047e04b40d985e28147295c11a87d5168a295c37e8839174a0a240c0862f084221ec0bd83fb007a051c0348787014613b4426893b13ee053c36785e70dee29ec00288051086082211acbaf118a0bf43cc879b07861a043f289291412088a104c12d0411028e21085fd14ae0a240c08b4510f61e643cd885510820f0c11a88ef0d0209cc38788a7025a0d7c2f585e30d9e02740d980a286bf2e6c634424b8f32092a1aacefd1e1e246a18cc289007a071a18ac09d1319078e18c88fb081e21645d687d514c62d1411c87990f360f0c3c68315090a1f745a381b105de1f920d0c8ef12b505ee0bd854f176205ec0d08ba506be1e643cd817b0e3620ea0d0cbad10b22ec20bdcba70b4a1f540d0885b0f2a05ec0d08795174e0eb41af86350faa216c1aa8a6f0d36089c42b8707076e2ec20bdcbaf15ea237456c852b089e1a6c5308857175a0a8c0b3859903c61f9c46b826702f50d263ca8348876f0f0c35943558f2a0a7c1aa8bb308661f545d2885b018e0edc46b8267070a025c5d8858f06de2d1440386fc876f1e5414f81670c720d221d6cba70342162c5d641a1974a16941d68bb314ae0edc14484ed109a2bb447a86d1175e0fbc0d087e3069106860b3829f03410fbe5d38633174a0d7c1fd87d505121b440a78b43175a031c10d8069119e18fc3a780050d9e27da1dbcbb10f361e643ea835f075a2ecc02f8a5714d10eb61d68bb082bf2e945d783fb007a00943d940a982ce1d1c2148a7302be109c293802712aa07d40f986cf01522c6a1d6c7d5174e2e941af8289168a26143f9808908521afc0c083750f9e2eba1bac43306cf2e941fd803d0a1a2e44060856286bf0d7c4c28bb086bf244c5d3435595de295c2764023916221343c9852b1039008601180210fd503ee07d80fd12c90d46458881d0fc60e4a192c76f03c2157a191cbb517621a2c4c288ab0b250c365da87d50bc9017e02f82bb17610bc65da8b6b06490aee5da87d514ae0d7a152c5cd175d09be508830c84d3120c4de88f881f337b46a88535054a30644ea80f9182d07a61f5855f0d221a5c48640ff9aa22e9461882dd1e363c7460c837512ce06dc29f40ed90420aea02fcbb101fe017c0768215175903fe5d78aed1412239445789770c4603fc0f4877314b61dcc499879912e107a65d788e515da25dc07f88af1412188c499892f03d2296c52c896911b107a65d788e515da25dc07f88af14121b8413440ed81da2e9c31a8491092d03b6178819f01da2e9c041c633033e0e0c2c881e904de1e6404142f188422e9a083c85f15d6172a076c8af15da23bc0768107075a25044a1835511b10ace6f6882c856311c45c3405f80be18cc5d3405f80be2e9a0f6c4910561017e0f68ba500be2ebc5d885910842067c1c1826f020a2eb2137cba5175e10841fd863511de00f43e384910302162c24b828903d209cc1db88b505de25043a78ae1109a06fc03e826f0f0e0772137c3ef07c209bc1a041e98f8e2e9414486350922125c2c5818108420fec477803d16a6239c2cf80c709da07a40348787109a108c1a8820c83db28bc5d8897b0d061afc5d2805f175e00f447784210c6a14c404186ab06ce16340cf87d1092e1d841d68b33051228145058729109a05a40f680c7175a1e1c38e81dc84d718bc36541ed853e1bcc56b419f8a3e110c1594107820e24020b0cb1102c1061650481ec820b1114365405f80be2ec40c28aed11ca1644082868b00920b3424b8941076d04164728107020a22ac56c844f0fe106165d8805f141223bc5768749156a24f44978943134a03fc4fc84e90d8a2a1c21d40e98cca260446840838a620bc202fcaed174a16441c188dd093a09ac218819f0fa624842318bb114ae261437e886f00be0e0c2c887d314ae2bb44378bb1130a067c231843110b212bc177868b0fca13b42188383033e118c2c88785095a058c06083b3176211c423587d3094606141598323019e020c2e0405f975a2e9c2d5805f155a2a745578951110e03a432e830284d709ac52b8bb10b220e0c24e8aed05ee261446e846f04d6295c5d888af0b220e0c24e8aed130a23744378443056628244e8446f970a2b8408389410e4a1b64504846e8b831b3c4e7447d828212b2159c1850b8109ae5d8826b15da1a6422788dd0706062c5708591093a1a543b08943126628244d280ff11b109ae34c844f11ba0e0c0c58aed15c21b144fa8ad9075a250423e827284d31454301826b056609a202ec05d0da51bce2d287e30de5238e5b283d280ef01dc36f48db976a298c23488ed0f1923660808be0800f090400341c38386308a33ccb6507a63d2a138cdf50cf103a65fc827101d209ca33ecbaf06120da433e437b848e) (q (ReplayFast.packedGroup 6 0x29c30680d107ba014c0504045861e0112051cbb1149e10f41ce81ed174d020e5d88421174d01c642d80f701fa1362011c023175a162c5d3404d976a0e0c2c88077051210c441e8c7708d611c4231821f12220252011c025176a028c5d984310b220ecc7e28f071c7a2eb42e88dd9120e002c337842f0906230c0268ef10cee2ebc2de868911ba020c5d2807120423fd47ab8f4307d606042e2828900461ffc347869911d209a477d80971e1e3d8c6188120815320fc7138e30814701345d785bd1e0e38f45d685d11bb2241c005866f1aa210bc24188c31de219dc344880111ba020c61c8ded0a6a3074723808b169a0e3c57684ed14b629642278b0b1626239c5d28025176a01c43e390211fea3d5c5d88f4316a622bc3b78f630d262e9c6b28a710302171424c83450d32217c12e88e91c4e128429d8efb1e1e30c47a58f5f07fe1934357841f13aa28740dd822f0ed221d42fb404d80e22e940638025176a0e0c2c883fb007a028c5d983b30a1a10cc144811b00d20dd4368834b029a016c0d58c7701ae04dc02681350b72118423687af03fe006c5d840a3974a00f403883fb175a020c0638025176a2ec4144811b0f0e01a40c085c500be23bc61c8b1316162e9c43d8b530f8e041c35f8a330bc61cd43bf863f0dee053c096899b1369020e3cd87991762020c5d78773174d020e0c38025176a01c4051879b17621e640808ba5007a01c41fd8187004a2ed41c18591175a2d4c5d386bf10f612445f5828904e6125c1258083114e0d7c17789b9013a21dc1d5841107ba0f8435680690a220ee2051cbb3174a16441d9828906e9025e78388bd064901c65d88421174d011e16c83970355011601e850d05aa2862012cbb1008e22e40e38025008e2e9c2108ba50dce01c4022840f0faa298c5a282391622025c02381c7004a2e9c2108045174a298c3ea8b45047201c45fc80a9013a02b40d040979766028c46e85dd021226dc47688db012e09ca056c7990f360f0c1db8c5f049502a65d7803d07f6103c53183ab069a0d0442687e881472ebc01e83fb0dce103c3098705187e0d8c1a9834d05aa2c142238b4702fe22c2038c025174e108418f8070812f12140d88315076d01c60128047174e108447d830912b6078c5d7404797622e9401281c711422ecc0b385290b320bb425385e10faa2e9c210840f0dce011c24080970da6086a023c383070e1b22022c383070e0362012c8ef004a2ec45d281c711b61c6c2108ba6806f115c405402380461ff2013c19711ae1c2c3f34025976226140138a3717661e5442d8bb1168a071c0b387d5011224945d3829f004a2ebc57a86cd11ba22cc1f88a610a56064446481b10d66045446b809d123200dc4654025974a28dc5d987d5004a2e9421084330f2a1114044892510b62d143ea8a61008a027404b86b311ae089c0d787bf0b410096366842107f60a7c044859902ce124c2868c790706085433d83490fc612b422f8025008e162c2d3404587f60a7c2c788cb04a61efc1338829006600bc3c38037848a203a013cbb1130a009c5d98bb1038e2e9c2108ba50e3608a2014c8ef144d009e5d88ba7038e2e94014809d012e02444c2802680532ec44c28028804f071c2cc816701121acc49286cf006e29bc536825f04e600fc1448713069606443f387850726009c23286d0806f022421081c7092612140f381a7069600c414487128053028c5d28bb1174e10845a281c70b32059c0bd8089124a01140388411185200a40d78183018a00c411386b3022a0a241ba80b70e262ebc1d786cf03e60bbc03483f702f20e6a014c07103662e9c051804514da29bc0e38bb101122e94210859902ce05ec0148bb1174e10840388c290366071c0448ba5168a16640b381b10d66045414480a908660bac0c887e70f0a2ebc1d78501004e23443dc845b08ca1d5c01b86d08053123c12f8709007e0a2414f858f00522e945d8842101520f2402d40a99762069c1a58b9113fe2eba014c4330fce00a45d74071974e071c5d88089174a10840388183051224945d8837513fe2eba038cba7014601145368a6f038e16645d88089124a2e9403881c717622e9c210838507020592038c3ab05d601c40d8848f04be00fc144829f0b1e016c507841480e32ec45d28421069627fc1b38bae808b071c2cc8167176202243a38925174a10845a2817b0faa124c1c1847b008a10442028071030600c4054815f05de0e643598115046e1adc3898baf051e05e43a985aa80e310845d281e708f60e0c24281670daa069c2c781b10536057c3a981d7073501165d8842109260e0c0e384850faa2d1437e859902ce02243a38925174a0eac11f871905d60304056800d030600c402280cd05120d4405b87fd119e01c407a42378d9e07cc53587530f5e0dea0f3c47b0706166421982eb03222ebc05481870bb9033613987e5099a2ebc1fd850d119a0cfa022cba50062060c1c1823f17620224492859902ce1acc08a80b70526190414f842500ce06ac15e804503cd02de38983750d9e2ebc1e388d0815b2e9424283830b320eac17580c1047e11ec5d88b4511e61b542c78617046e0a6c15688cf019a0ef43158bbf015a23443138265016e091401b8b8281472e9c0518bb082bf0dbc2108ba508f624942cc80a905de057c46e8367175d057e2cc81670e8e) (ReplayFast.packedGroup 6 0x1ddc027406b825a12fc099404f8bda1d440d4404d976210845d34049843a050a01dcfc5176640847a68f651ef228544ba889b1f9227647a187c480573f545d983cd1f8a408477d86551762173c7a181e88047008c0158443176a1f54227833b176100ae5d2862f005604d401d8049007a23bc29e899105122be43c34049826a00ec5d78afb0056033c5d8402b8056008c5da85910092013401d858b174d01365d6829f05ea059c5508215074208c2024c03b058a04d201dc02b026a008c0cc89910092147c189804d0faa01ac52b88ef10722e941448af911c200f4317803b0c2201a441a81630392013c4cc406b974e01345d789ff17610136011851f005606645da8591009a13fc27a8311062e13940508ba6809b2ed40158ba5009a0854135404d974e2ebc5da806b175a04d401580490046017c5d38a3310f626440268bb50316087c2c8807711de2ebc576831302322ec404c8a09115e145429281af0e420252035c10917610126024807100d601ba038c049026a2eb42998bb080df1f542548bb080d700ac10a8105174901260158bb5009208540828ba480932e9c5da80a10056008c0c58ba700d601243538135009a00ac01188ef03322ed402f819509fe2c440378bad11a621ec3e38a33129e09bc078813d1206242c304406f888a094c10e821f05f61ab2024c02b004606544778a33026a017c588894b117626440268a4f171e2ec45a98ba50e4e142c024406b976a2e9c0158baf00d60bd40848bb080d72ebc0358a09176101ae5d389e311de01340128bb0805704d401185c304c209b45da8b4302721664035885b0ed600ac01185c3176a1f542548bb080572a840b6851f02ce0b9411e802b048a1ed2035c02302721664136826100d601bc01185c3176a1f542548bb080df05b42c7406b80e22ebc12c802300762e9c35f81350272166413a826d04c2066408a887b154213040b382e514660314388823d011a06ac037806b0b2d04e601185c3026a2eb43b68bb080e3008c2e385c3176a1f5409a89910645013609a802303322e945d881790276147c03881390b32059c260803708ba295c42888fb029a008c09d8135176201341fc82ba829b2ebc27886e118ad01c6011851f176201c40268bac80e32ebc0a688ef121e2e9a026c04d176227fc5d3404d804604ec28f8179026a06645da859102be04d45d28bb102f204ec3e38b53009a216c3b5881700e22c04011819911ba2bb45d888af0d162824310841712461e54278861b0875013646e804d121e2e9a0afcbaf033a105c18884e50532057c16d413b82f22e940b081390faa04ea0b0c17917622e9409a802303322eb417883bf02f604d45d8868b02c105ee5d788ef13ba13ec01a8c5708e211cc2b5801b043e08820b0c43d02c105e65d881350046170c4e6822882bf08d4233836c82771114365821509522ec209acbb1026a008c4c2813b02be23dc3b18ba682bf2ecc011851f026a2614477814d175e282420a8ba6829b13ec4dd413b826a26140118ba702760b4c4ff8bae8277008c2e184a3176504e65da82150046170c22286cb1749041e5d78af5020d04d65d88bb311de2e9c4878023176a170c251898b004504b609984c50275048625d8a8e82373bc45d78f070b7a0ae208ac5c305e104261c189891725041e5d78a090c4103666188ef31011034677d8654818b16941ad4099975e2ecc3458bb1115e2d4c5048aed092e0d744e8404994661afc5d6887b022223bc18e4025979a2eba011c025176a008c04c80c50092162c5d340c580262eb42f0829f042a112c42381e5034d02660128049018a2eb404c8ba6819b00b40d140c58b162e9a024c049176102de7ab80b6818311ac22a864680932e9c0248025176a2e9438d8420811706cc20780dc80932ec45d38049084101460ae807f095501260288bb3004a2ed40118bad174e2e942488251175e23945048aed115e1bd4024405786e20cbc4ca4051804600945da80c10b2210c40b783b30a520bf41768ba70d7e06045d88ba50512014400c87fd11ca282441989150f12015a028cef3175e2eb40c08023004a2ed40608591086205bc1d9852905fa0f347ea85d11c7a3764483880120423fd47ab828900a200643fe8b871e8635947138a3d08ce083c115879f1c623f146f68e47105a022c60c84cf06420fac2af868f1ec63de415f869d0e9a3fb47ee8975142a3e041c1878881832ec40608421174d03065d28023174e00945da82510dce2ec45d788e5175a124435f887b0f8e2c44519846911b21e6c1ce86350baa18544ab88bb154631ea05bc6a501463d8a056cf570d263d8c7a1855e814f0a8433340a38a361f842a34099976a165404c8bb30a6e10845d840a1870610845d84023804a2ed401185c5174e10845d84023974a008c0128bb5042a09aa04cca4f0b45020e7798baf1e0e3dac7b683c10d1a278478d82488047008c5d6858b174d01b65da85c5070610c43b24055851224ea029c019175e1ffc1e08a3d0bb21b3c458895f0e262134036402380a62ebc4778bb100462c445d687c708d22e9c43d887f14662fac09c8099073a18d4578813c80a7020c0128bb5174a031c477802308d20a245888055030200f403e83fb00d208345d381470c862ec45d687c71466028c5d982d700a604e44eb839d1546037a029c28900fa))) (q (q (ReplayFast.packedGroup 6 0x20c40d488cf13d20dca135c8ef1412304c419810484d30e8c7ab4201884e12b417781690ce6204a0cec75301a606e42ce89cb101d043e60982170b220cd455b886d0fce043c08041138332235c449800105d61f8c0d484a5021f1d7454540cf919a192a064cc131f021a5c34e811d055604542ae8fed11e228543d88f4b18623c3c21789491df501c63f1851f1125000e10a8bad174e000c3cb8071092e12445d8407180061e443cb8aef0ed608545d68591174e2ec42488b5302021624510823f114e13a42188818800708545d6821d1826085c2c88ba700062ec42488b53102e01c42278a5914ae296c24b81ff035e220c16d817880e32bbc038844309d901c610b8215175a2ec45a98817174e12440018aef0ed61644038852905da12f454184bb110608fc0ff4071842e08545d68bb116a6205c5d3849115de16444778113000a1dac0018bb1042a2eb45d3849116a60a2451988ef042e205c57785910192164425d8a79033a01c421340c9847e03245648ac1158a220c31981ff058205a406782ef094a080408740c9843e087460982170b221e14244829911ae2adc0d7884f03521ad41608adf02d20322089cbaf020e22bc117875901ca109c080811282f31e14272411385de1722087c7e315bd033e577876b021a254c589811309ba043c19687c081931f8c1cd40719306122a001caef043e08746098bb10006033c52b81ef0721000e5d88b53000a08545d68ba709222bbc3b5821f043a304c10b85910006113c52c8a5b092e07fc43381af05b61394175878502f201c42fb874f04ca18fc4d389af035e23bc1178baf019213aa001c217042a2eb440b8aef043e087460985910cc213445478baf076622b44538289033a12e423184b3096a04141c482db0912235c55b81af006606a407281ad000606ac034840108060a5a0f7c8ef09da21e43fb419d8862304c10b85910f0a0a640d7819d03522b7c0f782c084cf359429f4261947e359212fcf6d08a2268c418425d91de24c20ffca2103fd09664328a210b1207fa103cbad0ef6081c10b87f484a7171451789f084972eb4361886714461df42d742498b8a31420d0c1a1175d066e0cc819b0f79082e06e86b90415091635e86a8847f2ecc52c8662847b14e402f40db81b6101c53a423986361d0211bc5810c8e032c21342319c7a0acc60c422f8d7a223a0d8c5890c6a0aba08ccbaf11ba17fa02fc11903610086618802100bd08b601e83fb028e1e1c098863e82db1a5c0b642299446183c3c38131101d04de620813709a5089658985fa843728ec35e863509cd082e2c4884484132f440d4812b07c5081622784310fad07fe433833c83db0fec0f641ef82d21f8c25641ed919a0fca0f4c51f05f62c320c9c193043a09fa0f3ca0b10d6180202dc10111de2c444638b75145a0a140f3810d0f0206b4342817300b505fe45e8efb015a3c3c34b8c310d3a02dc0bf41e7918e28b433f408393b6208c041837e82db28547af816c83c3207c5f240a38a36078405141e3871e148c0f0c5bd13c9060e21881798ada118c213416d93b60112044caef11de0222052cfcb055605344158182811321bc032404d841e38c45d68e3d107e17442208208808b3f140bc40239f8a05b45d9400597622e9c2108bb100462e9c1168baf009a2ecc022803d0a1a00141fd868312f6031c144871b021208940d785df07da18c202dc41b014900165d88023174e08b45d783fb145e1afc4bd804d17662eb43e3858b10f61a1c0c082890a1a00f45c480c70d5a158c2f483ed07ca233400282d70b4a18cc02d801b01121d3c43983ce83af1dd40c341d58d2e28540c3cfc517663f541e6818682db050c415855d022a05b414e41c79002249a0c4c11d031106c608a82aa831704ec7af8697027a062a0d0c03906d218320cfc8010129065634b877903171a7450a8c0482f33f240bc418983060aaa0bfc11d142a05fc1554187828a30120c2cfed053a060e2ae811482ff267408a417b85561de45a4811482f33f145d981431056157408a82ab02db10241e6814482c33c1c34481e1099d057e7ba82c882af283434f414d941a3f7a0a2c9750d3d050e4ba8fde827b3d947bd413b9ec61a4a005c00b0cdd04e6334866e826b002c336412fa03e1962096d01f0cb5047681086588233408432f4115a042196a052c0a5035101de03b8bb480e301c45d9410983020c62074c0e9176103b60768bac820b20f45da40df81c2037a073c0e70615033e57780ce81f711e45d940f183120ada016c00d005903462438810818b08141cd4007825e001a023c03d097212dc0698046814f14a417140a189fa1ac43b3409583de30ea027c1450df10136011830d009a1c6c027405f98620b7407d81b7014d013e5d88023009e14c45d68ba70d0621ec3438a3b04e602845d88023009e2eb45d3804d018e0fec144803d0f0e051c18680950b8a017a04ac5310d0609cc51d868710f61f1c5a985e9012a1aec5388735092e1d8410584ed0c7e217c572871c81432ebc46e82cd0d7618d42f44095974e1a1c263408d975e3bc4068404f80460c34027871b009901c64568ac70bed013e0118bad1762013c5da8b6d02ad01be4e5863e809f01345d88727033e2ebc46e8aed175e2d4c5d687c7004625ec504843704de07540c282a5023a1b1c4ae85210a5e) (ReplayFast.packedGroup 6 0xfac5d38bb1146623bc10b818101ca1cf42bb8579102e0a2406681010d860372080cc131aca2ecc218821f043a07a47fa873f066a0a9c1be8ded1e0e2d345d98c131e861dbc7c0859107663f1471382151c7a0984734827112923bec1008f0f0b9e30c46a886910d2e00ec5eb880102122d9409980f78a7e3062059c2a7146610c410a8bad043e08746098591035e1af431a821b09ca17a41758785013a21dc3a980b311e503960018bb308620014609821f043a07a47fa8e69042a389c130822b1186310c783806d1de62d345d685d11c7a04e416181611e860fac2c8810507120b6c24480330e7e0a2455b82a7021e109c25a84b312f2183c06985090bb501b60028c13174e23bc0c08fd51cd2085471382610456230c62180031f8a2ecc21883cd17622eb42e88e3d02720b0c0b08f4307d6087c10e81e91fea0a246b28a09146616441d9821702021cf440b806d12f63d5c0668f8101ca03dc07e825f036e1a3c6a88697033e1a744a4811d012e05ea072ca3311de0f342188c13060637b41388949012e04ec34b869d023a0aac08a855d1fda23c450a877908a22bf4072406d800a21b419a806d03a104065d88ba711de000c5d984311826282451981050d460e0c50040e58c660f9a066c0c7066a01b61538431043e08740368433119a09b4019899709661fb2038c003176608545d68217174e2ec4248807118c21e442c48a21019a024c5d78a090ce6228c2d683f507aa180c0b887a510b9033610a8bad174e2ec424880710f2228842c48c61042e039410a8bad174e2ec424880710b12000414c821d09121e445108797020231840ef859100062ecc1d98431043e304c10b81e9006603345a28b390e6221bc0f38a5f16ce2074585828900d21e1c0d58a5d005e1dfc4668a2681cb2ebc50488a30b5a0dcc1ea87a5160103360018bb3000a304c03881df043a08545d68ba7176212442c48001053200cc244873f042e044c39e857705122adc15380cd0a3225e43c387a70f4617e2066c00504c201c46f68c1303be2e9c0018bb3176208545d684910f22288410e8589000212245198e691c4e08ac4618c430ba238f409c82c302c23d0c1f580cd1de6044c2bc828904e2252455b82a7144615dc218821f03d23fd414c80330e7e1e5c080821704b605a40ed81c9132e23340728401064e0cbc4bc87530c15044e0028e69042a389c130822b1186310c78380cd1de62d345d685d11c7a04e4161816100062ecc6098f4307d610c410f807103be08740f48ff5174e2ec4248858900020a640198a3309121cfc3c88a210f2e04046f682170b2204141c18289156e288c1538271021e252421384b5096625e40728169094a143413540e59f022eb407682010d0e22fc38b860f104e04c2066c005042a2eb40018bb3182610c403881df043a2e9c5d884910b120004244879114421e5c08085911412033439e8579051203941538ab681cb19cc45182ef0cae109c069859c819b20cc0824071842a2eb45d38bb10922000c5d98431042e1644038824f02d20cdc5108093175e2bd45d78a09045e06a433988a31255024e10f821d019901c65d88003176608545d68217174e01c44c28b45102e03940388005042a2eb410b8bb1168a26144ef88ef172e15442b38ba70922000c5d98431043e087460985910e6207bc4258af30bb6044c5d9821f042e16440cb88d700020bac62c82cf01262c7a089c1e90e7e2b5c1448335054e06743c28427095a11fc14c82ef02d206bc266881281cb2ebc0838af514861f3c54680e50602219a038c8ef00e21f8c28f8a5e80e300140388baf0512000c5d98c130862087410b8591022608942bb857903fe1d74160816907361d1c3f3848905322adc01982a7052e034c200860e83ff085c0028215175a2ec4112873d102e000c5d985790862304c10f8071175e08747348e2704c208ac4618c430ba238f409c82c302c23d0c1f582891de6044c0f48ff5174e28cc24881ff042a2eb42488bb3035e1af4036847683ff04040d4800109120a6455b873f144600cc153825b02d2076c0e489971bfe37b446689271f0225241008687081a1c5c2d7889f138608a4098859d0c4d010e579884b146623bc0d481ff0c6a090c4a787bb008616c4271426d8a9a087c10e8c13018e0fec466873f0c961eba135cc130a3e3fd460185270a323c1c5a68bb3086208742c88261020a0e2416d810f091200cc21385870e7e25e42ed80d30c1d096e1cd875301a610043074225800a08545d68003176610c42c88ba704c239a4713822b1186310c2e88e3d02720b0c0b08c131e860fac0388ef31e0e2d341448baf0226087c10e81e91fea041408784a502d20e242448a23042e0e0c7c080ed156e37b40e48dff124e25241008717044a2ec435188ef0a06096c5798a270efd096e10e8c1300062ecc0388baf043e07ba087c3831f02304c0878efb1bda09c44a442019df63c1c5a68bb3079a3f147ea8f5702fe1c343ff8b22821f0e541d18f6b021d044e10a8bad174e2ec424880031766087c10b8591032e235c013806d000205a419b886708ed043e7ab870c80e32bd403880050512164410b821f00062ecc2188215175a2e9c5d8849115ea23bc11781131412043c153825b040209ac0018bb3043e2bd4609821d03dd09ae135873d0af2205c069810701ca)) (q (ReplayFast.packedGroup 6 0x123439581a680232ec45d3849111de002c5198b45130a16443b58aef14ae00442e185c5011e1d0c3388245084e1e44444823e802300145d8800b130a277c52b88ef15de21e4001858480170014005829f176200444c489df085500464778ba714660014001800b053e2ec42c88011089e15a42e280dd0d8610aa008c8ef174e28cc002800b053e2ec402388ef174e28cc002800300162c1c14f8bb10ed62d4c57780110e8621e4044879704fe10c42e2823f0415011e5d987a901ba1b0c215400b97622e9c005838b0712011c00985a9175e23945048832808f002c1c18f81000a0e241c588d7176226245d38bad09223d0c001859104c239a47838a3313be07441228d510e7e3bcc5208047089e125c5d983b30096170c2dd85b31fea01cc25a806b06fa0364344848307d6230c6218b4d0ede01dc7a58c311e1e3bec41f8e271c6101ce7e28427072a0e8c7b58f571bda071c24188c3188605841f5868f0d2e061c50a8779012e20fc7138e30809700141c4838b11ae1612023cbb1001626241c18ba7146609144778bad0b22011c5d984310096170c2a28a5f0fc601cc02585b30b76170c5d6800b008e2ecc1c184b51c4e0252039c4ad00e6109c177863704ca2ff2039c169163e2f4419b404b975a002c0238bb308622ec44c48383174e28cc0e88baf000a277c1c4838b11ae000c2c8827f04f215c4153828d1c4e15dc04a851f03d21b7c2308234808f2e9c1c18bb1131228cc12288ef07120e2c46b84910b221dac5a98aef008e170c2ac808f0416109c11f88a70241011e00289df00061612005cbb1174e2eb4248800500e6000c2c8844f0ad217140598bb306ee15dc2dd80d70a5212f422c85b301a6117c02588e5141219244c1858903b22bd400982611c4e08ac4618e3d0ba2002c7348c4305863d0c519822f1bda071c718883f09de0fac066855f1de200b40d1872b008d035e002826100062e9c5d88bad092201cc2c8844f0ad217140598bb31c4e08ac4618e3d0ba2002c7348c4305860ddc2bb83b31f02170c7fa873d0b6616ec7a18f0702c228cc47783eb01ba1af43618d5101ca2bd45658baf1de62d3406b82ef02d6109c5e884b90966034c03580f506f20ad4143859d106103d63b780771e9630c47878efb107e036471840d79aa208ac4618c431c7a2eb42e8800b058605841f588ef14663c1c4a58ded0dda071c6b28d7d1c6214fc41f8667012e3bec17f80d681cb37b45d881e7174e23bc00280030b2201cc22785690b8a28cc06e86c30d7a3d0c7348261175a12440598bb31c4e08ac4618c431c7a174400582c302c20fac78383770aee3e042e18ff50b6616ec0e38e31107e025c03b8f4b019a3bcc77d8f0f18620df40c0873e81b335940cf40d79e9601da066cfc50b8a3e042e18ff504a607445aa8f57024e04fc3e4813b15b6206c40a8697162612840eb40b394b62964433847680e72ec45d38bad0922000c2c8801117661f4c06b85770af2170c2e285bb1c4e025429482fd01a6116422f804b11ca282444a89830c91012e29482fd09661644218816f00262ebc17485a90e56029c16c804b034200e403981fd12f1025600282610456230c71e8bad0ba2002c7348c4305863e047fa859117660ecc2188f4317622e9c7838161146623bc1f580dd14be1af436187e31aa220746f68133038e38c441f809700ee3d2c04a8af51de63bec13388a4812b13b443c87910e7e2d541be80d880ef2ecc1e68fc51faa062c7ab85cf0d221ec40ea401197622e9c24880030b221dac5a98aef0022170c0478183047e16242764011800a004403b8489051209f2047c2ef11de19c44c184e880e301246294041854e0aa2015c6350485000e5d38003176601c40158093175e01045368a6f10ce1f3c5d8406d92f60b2a020cba7000600ac5d9809318262ebc4728bb11412010439e8833020901060018bb30056024c2188bb10a520bf410a8bad097616441278169042e205c08381e10f5a2722017c21f043a304c2c880c70706103c3ee873f0f0629d2015c071174e01b45d78bb1005629b453785b4805701b45d78bb11412046457a8ef1174e28cc47780051cd2085471382610456230c6218bad0ba238f409c82c302c201c42c8800317660ecc2188c13042e0334323873d102e041c3c780fd103e0a2441881b7119e35440c08d65012a25240158bb3000a304c7a18d51174e16441d980fd036e10c43238215175a0a246b28095129202347a58579111a39a471382610456230c621811b1e0e3bc45a685d11c7a04e41618161175e16f41c780c70e7e0cd4153802f175a174471e864f01ca1aba017c13d011e286c2ec875302f201041e8802e811f03dc7fa898b0202127a015cf8100563fd456681d101ba260c4d38603007e1b0c5d38a3301ba001460984310b22191c2bc8215175a124410b873f14460cd40598b550256082448f809d0e020bbc38c80f5011e109a015cf07169a16f41c78bb3079a3f147ea802a820313dc27c840514e903de7e2869111be0afc0c340e596ca37b407b40cd80da2ebc5d88a0911de20cc5d3402b805605fa036c07100062ecc2188215175a304c2c88ba71762124403689850ace15445368a6f044e2c7c0d784330ae901b60028e69042a389c130822b1186310c0368ef3175a174471e8139058605840018bb31e86) (ReplayFast.packedGroup 6 0x8dc06582eb109e265a039c69113b61a5c7e486a11fb23fbc0c4401580e62ec45048ba7106600140168bb100020a240c0803d012a02fc00a807f17662d4c4578aed149e0ff4636814f0da20ce40a58ab709120a640474015974e00041288bb10d8601b405f802d0026164417680150a521224454833905a20834045875a812b00140168001007a2ec41448181085616142bd809302962ecc132833916a62bb461686d1039e07240a783fd0935023e0e4861c80ff00d40d14073976228245d38833174e2ec4504807300fe031c3618b8e810f118462b407f8e7a2e9c0028001030228cc01e8289069e2eb45d8873f0856161451182a7042e01fc58880870e721bec316881f1742315c389814f03ee18fc4bc878680ff000400281810b0a150c10f821d05122e9c1a78bad144610ac39e8a331762124401e80811766022452c8a5b092e219c0d78635043615ec48b89b90f0a0bac03f88770162018406e81ab07f61c52044cbb315da2ec44578001007a0a240c08c6d05ee073c0e681c9029e1f9c3688331132d020601e82890302315c389824d08c228a2039c5910c8d01c6132835e80cb276c0a28fc9023a05340c2405b8e722eb45d98a4f07be0a145ba86330dca31ec0b986048097308c3684047975a174471e864f17ae1b045b2404382ba12e42584041891215ea01cc565089a112c629403384622d92015cbad036a208407682f902d218fc0a789b5039e1cb2010c24b0215003e04380470df5000e78380051cd20082000c8ef000a000410a8b071762000c5d3800f0b8a2c445198a5f01ba299c01c400f800a000410a8b07053e000c13f819703362bbc5d988b90b2a085414f819305b61f4a000cbb100062eb4007836b0001003e0018bad17622e9c5d98a4f0ed62d4c577823f092216244328a2116222b8a000cbad00062ec45d38001001e06642e181bd00962eba014cbad0d0e2dd4103400f80062eb44328bb1174e003c2e284910055003e0008bad001e2e9c0018bb100962ebc01680288057174c23b86bd083500a62c8852905da10c416f86df02c608ec2b8400f9762000c5d3809300962eba000c005175a000c4328bb1174e2c4400781990b8612440258baf000201c410e821f05f600ca000ca3308722c44000838905aa0194314400f80062c445d6886517622e9c4778a330082000c5d38a3311de01cc6f68bb1130629942a088c100863e045d6804b1de6290424880291f8a3fd47a18f071c7a00141308e691c4e08ac4618c4302c20fac00787c3124e38c441f80971df63c3c6b2802b10da26a407f8f6d128a3d2c34887b11eae05b2015c005005601cc00085910fa60e2c4b5400f9e862e9c0018bb1175a012c5d78ef31482001473482610456230c621816107d63c1c5a68b1111de01cc5328a3309be260c45b8ded0002038c0218f81005612440148fc51fea21942e88e3d08a2016c4178f570d1e1a5c04084891aca003c13882b51aa238c43b7853f107e199c77d8b65114a2f5c01d4081800a0a2413e407380862ec45d68ba70922000c432886708ed010e015859118ed00ae5d38a3311de2ec45d6849100062c444328217043a087c039802b13120e2416d848911ae06bc20d81a91182137c0738541116e02043a781ad03c20a4c51181250e0213ac4d789ad101d00ae5d6821f043a085c5d380031762012c5d78491146623bc0088b1110ca02240618bef04c61b0c24489eb000209642c489ed0056037c45d85910ada1cf440b8043035a2b743bd81e115221eac4e44089975a01cc10f8217174e000c5d88a3311de2c4404480011306299446084df0a8222dc46b874f0b2210c45888bad0ada1cf440b880f035a26bc3bd828909d6288c380815281132eb410f8217174e000c5d88491146623bc58882590b1227b401581af01be27ac45d85910ada1cf440b81ad0ef607843dd87ab15ba2a444e44081975a205c39c89ad0e0613aa039c21f043a2e9c0018bb100962ebc5198491162221941c188cd0066000421f851d00cb27b417780de8067087c10e829911ae06bc01981a9132e1694073404b89221ba44778589045e27b2023c5ef175901062e280dd14be00e65328866805721944f68867005500a64778b11087a162426d40278a5a0102008c881146a1b8a005cbad024a0a2451140039762002c4c28003000a277c008829f0096009c225855b04ed009e0018bb1001600144c289df053e012c4778ba7008e2ecc0138a6d14de16d458f8baf0b8a10cc1d2402791de00145d8800b130a277c0238bb300060a7c0258167160e2d142c88ba714be1f8c0c885ab004e09dc1408065050617142dd835705261f3406986fd100e00e2008c8ef00162ec45a28ba7175a1244008844f0862110c1028bb31362229c2c4401197622e9c5d6849100161f344c288ef14662d142c88011176601cc2e185c50b7616cc2a48357005219241228a0b044e1bf452f8b6716ba1f8c58589cb065a02040698038810326145468baf11de19245a2842701f612b4177814f02d21fe419b89af01562c7a039cbb1001600144c289df00060a2413e404b82ce16440f2838b0dae0202023c00500062c1c0058bb1168a1dac5778a570e8621bc5018a7305262aac047403980162e9c5d88985151a2ebc47786490f9a277c52e8573119e053c3ae80f301d61b7c58f80390002)))) (q (q (ReplayFast.packedGroup 6 0x3f0c5d9803d1de63764323803b0b22191c01e828903020fec46680cf005e06fc2888507011e0a5a01dc0330a0e14447ea82a70e7e3c1c1e2803b0b22191c7ea821f043a0a9c06a82370196134c7a182eb109e157c4cb869106523c6c064403b92f20df401d873700d100ee7838b4d1df63c3c61880a30d223d0c064402181f21ec4327802080670a9c01e828903021f6461681f7039e072441a84ad019625e4034402f839e07340e487e7132d00560078baf000a00041448035002a024c016827d017e068a00ac015174e28cc0638bb10d86037200acf07000a2e9c000800f1cd20a241a78dd91aca083c7138e31107e098424188c318863bcc77d84d70ac2133c291801503022ebc01e871303f200640848a3d0a1a00d45d685d11c7a2ec4400842b0b0a288c1268217043e37b439c882d18320bfc051869104423fd401783831f023d0c6a880f91e96193c3d888df13b6143c02284531842055c0dd8965023a095c052402f800a00040c0800f175e00d4286803d0b0a10ac126821f04423fd473482611bb235941078289069e158424188c318863bcc2678e271c6220fc77d84d70a4600640848a3d1e0e38f440087131bda20b460c82ff01461a445d685d116ca0a9c0fb8be9174200bc00280010512003c5d7803d03021c4c0fb850d17d210ac1538ba112f2315c15884730c8e0a44306827b0176183a017cfc50b22191c2bc826d06fa3e045eb8697007500963d8801d004328544788072803b19446a84015975e00542c880350302030c24482db0f0a021c0824015975e060401a81090b22063439581e91fea0a2401e871318ae3bcc130842b0b0a09340e48081094a00dc0878646801f00140008289069e2eb45d88181174e003c4c28b45151a1edc124821d043e155c1b58a09003a2ec4007800500020a241a78bad174e06044c28a8d018e288c3e6838306d609242ab8019002a293420780a702d20d643ad4015800a00040c08ba71762003c4c28a8d04920874144834f175a031c1b5821f01423fd41e68557076611ec7ea8e6904c237646b2820f0906230c621856111d213bc50484910f6e0a9c71385d11c7a200478385bd14661f3c45e8d5106ea1af41c78ef1011a014c11389f31df6028c05b86911eae37b44168c1916ca2f5c7a68f5f11be143c34e8021054e2ec40008289030222bc5768c2310de1c4c2eb81c9002900867e288f11fda07041f48fc902be0b1c6be81b700d61bb44ac83e6803b2ecc4578aed14ae308c43787db0dde02246348745039211f200ac0d30959003e0078bb1174e2824419400f801e00745d88005002a00840178bb316a60a244578aed0f160d3c5d68025174d00be5d38005002a003c00e802117622ecc4578aed16a60a241a78bad0b220bb42138721004b2ecc504874515da0a943618a33126e149448b866b023e0e32010cbb315da2ec44578b53000a0004144834f175a06045d3842b0b0a288c10b8a090e8a308c0128bb30b220bb4127842702d2072407681c5110611d200ec00f000a000400e80bf00423fd400a8ef1000a39a413080011bb23594107848305120d3c4618c431c4e38c441f81051e86157c5d3801d018e2ec4361806d1eae060402987790ac2133c77d84d70a4602b47c08a150a1e2eb450485d11c7a20042c88095008a276c7af8f4b090e2d9460c8ded105900a64578aed08e211ac0254021830213f411c819301e205240e480ae803b000400281810b0a2e9c144834f175a288c007842b003a2ec45048e6904c237646b2820f0ac2120c4618c43002a3bc42678e271c6220fc77d84d70a4617444e080531466041439e80ab0a863d0c04a876f1f8a1a440178a09175a25ec01481fb16ea1a1c0108174805f3d5c3bc82bf1eae3d0c0c085850a8615e410e821f04723fd421582a70e7e389c5d08289069e38f46b288011bb239a417680431bda20b460c8b65090e3d2c7af88df008a276c7c0874b01b600bc3c48a6b0a0a074c401401d8b220bb4082824f084e072405e400f97622e9c00780c714121b0c5c7400f802a0014144834f175a2ec40c08ba70b0a288c10b8a0901322e9c5198bb1141200140008289069e2eb40c0858511d200547788e6904c237646b2820f0906230c6218f07169a02340518efb1c4e085c511842b0b7a1584267838f0ba238f440080530d2200cc58887390df6003c01483d70b363d5c05b86471e8602547a58fc5008e0afc46f80b11fea13f405584f5003a2abc3808b8e816301140af864d0d5e2d9460c8ded105900ce2de80051cd209840008dd91aca083c144834f0ac2120c4618c43002a3bc42678f07169a0e3c0c0858511d202340518bb100a61a445048e27043e08745d685d110023f542c88105079a3d0c7a587b1012a3f1415f869d01623fd40508f81142a23c47f6823d07d23f244ed864f00661aba058c3cd1faa16f40028e6904c200046ec8d65041e0a241a785610906230c6218ef1099e3c1c5a6838f03021614474808d01461a447a18f4b0f620afc34e8e27175a1744400811d055604542ae8fed11e2237c32786af04622d9204cc025174e0014144834f175a06045118bb317622d4c50480150446256457688af1466164404c81af0d7a18d42bd81110e421e12012c739004902ae1448181003609340e7826508da070a04ac8af01822bb4238804a811f) (q (ReplayFast.packedGroup 6 0xee414f82e105ae0c145d6808706d616442b6402b801e001400485c50b862ec45d38b111466037435c86bd0d86106c215887d04ba0a8c14f8bad06d6004401980051cd209840008dd91aca083c00485c517622e9c51980dd0d8610ac14f85610906230c62181610b76060414485b30b86003c35c86bd083621f442688b10ff62eb41b585d11c7a0a8c39f8f071f023fd44008c57185a389c0fb81c9039e38c46f6883f105a22f460c81e316ca3bf450f80a30d2200ac77980f91e9a1ec450a850f006e00f42c1827b12f2183c2b180bb005d00de7a1864f13b60f340ab811d053a04542ae8fed029a3f247e58fc50ca611c4233864d0ada09a42584033975e026c5048b5515e203bc41987c90efa048c09286450e721bfc2cd8b5f0ebe11241cf856d0c321cf40ac402f85ae2e0a015cbad002228cc06e86b90d7a106c43e8b1101362d54578890b01de1f2418e86ff0249003e0028001001217145d8800f130a2e9c1ab8a8d175e19240158bb3007a282c5028591051206044ef842b0f0e01a444e80370a2600ba015c03d0b220a240c083b30a1a277c2b1400f8b22001400485b3176200045d3800f0bc2004c294849b097a01ec1768bad092200ac176852900f612f42c885b30b760a240c08019007612d45d78253141220cc2b68915099602f2015c02b17622ecc5a980090b8a16cc2dd8001051206045d38253141222bc57688330c92308c1ae898301c21af40d2808b10e22c1444283b9129a11d40e2402b975e00b416d856d019600ac63f89df000200f400980050512060421581c90afa07143f7857e805700b416d82ed0b221714324897b00861b0c5c7400f8b22001400485c50b862ec4000828903022e9c51980dd0d721af4361842b001e2ecc5a98497002a2ebc01e8033141e31fc5028a0b0f0e01a401b851315b221bc017802b114e045a019cf07000a39a413080011bb235941078483001217145d88ba714660374361842b053e230c62185c30d7a003c00a8ef3169a2ebc01e86b91766125c7e1856102c20a8c0c0873f0b223e042d985bb0512200441986490f4215b44bd8ded105a307441f81e3015a1a5c013884d0065010e01e85b30b760a240c0873f085607240df8507052e25e4205860f01720ed201bc03d05120604616807d041a073c0e4898e805f000401e8005001217145d38bb11466037435e86b90b86125c5a986c308560a7c5d68591051206044378ae1139600ac4538b1f0ec218fa015c35f0dde2682013c97b1eae2eb43e48fc317663f547fa8ad906ba04a44cf80ed1e863db404b8779142a23c4350811d053a04542ae8fed0e6e13cc2694015976607444578aed06b9003e0008005001217145d88ba714660374361842b03021cfc2c885b30b760a2402483b3001e00147348261000237646b2820f001217145d88ba714660374361842b053e158424188c3188605847a183eb1aa23c1c2c88f810b863fd41448a09106615b405480291c4e025c03b8f4b011a01344ea8026801f2ebc01e850d18ae009c38985630e5607dc0e781c9005e1004195803701690026477800500020a241a78bad17622e9c0078baf092200544c28b4506d61644004802d0026093c16d802d04a2060401e82891466277c122842b0af6089c0e48071029500265d88005000206040078baf05120d3c5d6801506d616447ea8ba7130a1cc43e68b451cd209846ec8d65041e158424188c318863bcc267803d0ba238f44008f071466277c5a68d510e7e10ac2c28a230f0e183c03482a7043a087c47485511c4e00ac0048b2313323bec0f182911fea3c3c001802717663f0c3978a5710c604dc7ab80ad016e1ca46f680f916ba0afc4168f4d0d3a30647af804317622d14002800103021f344c2886314ae0a245d389df144610ac519836b0b2200f4466802f038a0d7c0a788ad09aa201411640439f02192450a8083141623c4399888b07b500ee009802d0b220a240c08019014e1cac0d140278212063200ac0151766009c5d380050002003c5d78289007609445d88b531466010c0c08bb31466293c0168251007a0a2410e821f05320b6c1b882e70296063c132860506be2af436780450d860372022c1f703e600f4144842b0392073c0348401080609ec258404384fa1b0c06e4027800a003c5d7803b04a200040168015051206045d88ba700261644176852905b6009c32384e5049e08dc45483070296010c28883330afa15fc0aa8151136a072c535840b06c1010e61681c9066a28cc36180dc80772ec45d38a330076031c36180dc80433bcc5d78289030220046ec8e690fb228f4010403b802a003c5d78bb30076293c021851309fe21f2021cba7000a000414480150302003c5d7803d17622ecc5a9834f175a288c2c2821700761ce45888a4f002228cc61686d103f2053c61082f3035a18cc086831d155e2ac454f896d123e181c57580ee80773c1c0078ef3000200140c0858511d23bec7878e6904c237646b2820f05120d3c2b084831186310c2678b4d03c6389c10f821d042e10ac1538ba7175a288c39f8bb1002a2ecc5a98fc3175e00f42e88e3d10023f542c8899900563fd401d83830a9a3e047a182911aa2157c0018f4b00863c1c7798baf1002080c0104043837e141c1e28020807706042c2821d175e087c4cc8ff50b2223a4144842b0e7e) (ReplayFast.packedGroup 6 0x53c6a884cf05e605f402c856f1df60f4c26b8523016e1a3c50a82bf028a047414e81150aba3fb40a182191f91003601e81bf0a2621f2001c009001615642a980050b6616ec001802d1762008c5d98b53030200f422782890026112c29482ed0da61224395873f085600340fb81f50d9e0ee40e4809f060a132426182950eaa003c4bc840b0cea015c1d3400d800a39a413080011bb2359410785610906230c6218bb100462ecc01e8009089e2d4c0c0828906be22bc77984cf1002002c2e181bf0a2637b44168c1d107e3bec26b85230b7616cc00180130896122439f8507078a2b844538793038a2e9c5d68a23005a1b4c3958fd51fea156c00b8f811f8628cc06e8867022e04a40068f4301da25ec2af87371eae02b40ca400b800600b4004800b017e1b4a005c009000a0604225857a8007005c5d8802317662eb40008181007a00242278289174e28cc00185c30b7616cc2a9855901ba1ca4361801500222c4421e802b04ba21f408b884d15d630b4077800b013a1c04177886100c20ee200acf07000a39a413080011bb2359410784831186310c5d88003002e2e9c0c08a330046037435e80151de62d341448bad0d86288c215873f1aa2170c7fa80090ab6154c2d985bb0ac205845d98b531f8600f422788011faa006c0f881f5039e07246f6882d183a20fc0f18efb1e1e007c051802100d20074367851305ca12ac26486050c0e229c012401b9e0e28cc06e86bd002a3bcc5a686c31f022ecc5a98fc3175a00f42278dd9041e06fc0e2835f0a261e4c4538ae110ce045c6f6882d183a20fc0f1800d12f6006c01340258ec2219a010cf81141e10043248f4309a625ec7a58f570315007e71e8bad112e0d5200ec67512c5006e0568696801b053c3248a27141626bc0374003801200340048003018602fc36940038002000c0f881f900462ecc5d68c21056a001473482611bb2359410784831186310c2b081611e0e2e9c5d88009089e060400b80291de62d341c781bb06d6114c0fa8a3d1f022d4c7e185d11c7a00f4144880114461614713821711d237b402d8efb105a02b400f8c190d2e02dc5b28a1517ae05147a6801d13b63f240a68fed00be15742218ff4801b1134000800303ea07c451e8ba7000a060473482611bb2359410784831186310c2b081611e0e005c7c08bb100462ecc5a98fc3175a174471e803d0012113c14488011faa110c22580391fea12240208c53156e003410b88e9039a389c45e81e31bda265c4168c1916ca3bf450f80a300363bcc01085d11c4e20b460c8b651f022d4c194832f1e361e1c5eb86f71e9a06ec01240219de63f540f88f071002376473480f91e9a3d0c0104029976610f45198b530922282417b87610349006e36d82f68007001400081811cd209846ec8d65041e120c4618c430ac2058478380171f022ec40118bb316a63f0c71e8bad007a0024227828911c206fc0e2835f1fea144c288850700f222bc7798b4d10fa2e9c002800103023c1c2e880091aca0a244008dd91cd23f5422580390912314c55b873f11d20a9c1e28e271df6078c07c8d511e1e000c0518f4d0f62285447880731e86193a00bcbb1004600140008181007a002422782890b8a031c1c187b704920fec39f8017054e085c10e821f0a96033c3c381ed119a0a4400d81cd00b9006e5d68bb316a606fc0e2835f0a26141c0a78265115e181c31f801b068e20844128177028e12543ce841907320142011c4310011005e2aa855304f900264778008801f2ebc01e836506860d1c2838978801300242e285c317622e9c0078023176600a40028009176217141448181174e005c14f83350d8628cc06e4029975e282457688af0bea192441b810306b9005e004800f004600f45d98bb1175a005c5078c7f140a282c5d385c50b8600445278bb1051210f4394887d04ba277c4e9877f109a1e1c08b81dc802f001400485c51f02008c7e18e6904c200046ec8d65041e120c4618c4300523bcc5d88ba70c9225ec400800f0b862ecc5278bad130637b44168c1d107e29042678efb09ae148c05686971eae0dac2e88e3d007a114c5a98ff5051206045c7887d10ce3544426876100fa30b4179801703f2389c6108c19105e238c14580b7005d00ae5d68b75005500be7a68a151ebe0192015cbad145e1a1c0ad824b01b900a600780090b86008c5d98b110fbd008e00485c517622e9c0158baf1412008c3618b8e80472ec45d38005001217140158baf141219244c288330b86094c7ab8261000237646b2820f090604d47348ef107523e047fa85b30b760a240c0842b053e2eb471e88c30ba2310c2678023000a00ac2158009175e00bc00740238ada3d0c01483eb1c4e3f14718883f1df602b42af869700663f1440082030ef237b450a882d004630647e48b6501a100ce389803f1f8a2ec400285c5174e2ebc5048649130a170c1298f571de23e047fa80011aca0a240c088011bb239a4029861f0ef228540118ded1f9220b44ed8c190cf23d7a017c5830b362e9c2e285c3053e2eb400882a3176228243248987130616cc2dd8001051206045198b8f034a092c3e48a670efa1bac38f841310fa026c3228af10efe06e43128a6b133e2cbc389402b8056001400081810512003c00485b30b762ec401a81090a1a30b4016807f05b602fc395842b1006))) (q (q (ReplayFast.packedGroup 5 0x2e9c4e189c700062edc0748226801f2ebc01e882907f6042428685de801b1e9c3d18aab0b1100265d68001176a0024531800d176100260008bad176200440048001175a2ec44298bb50f9a003c19d8a6d14de2e9c248886713f628840458015035e29340ae844f174e0bb42138001176a058c12a8b05122a0634009867c802b28cc06e40118eda2eca007c001175a2ec45da87cd0b362e02004c001176a2eb4004836b176100260008bb5175a1f345d88009175e0cec5368a6f0b6a2e9a004c181051200240078bb300022eb45d88bb5168a1f3419d8985089e1fcc214837500162e9a007c001175a1db45d8400980022ed45d687cd00122ec40058ba6801300440008bb5175a1f345d88b45001e2ecc00a8017175e237457a800914da29bc2da8ba6801300245da4017800a00440008bad1762003c5d980151fea0f347e288531eae2ed45a280c71faa3c1c3e68289100239a401e808502120fec3c38f43003629b4537841d1c4e205c418822b12ca24fc461868918860fac3478ded124e38c441f80970ef20afc34e812f053a04b42ae8fed11e2237c7af8f4b18623c3c77d80171de5006e5da87cd0675005e2da8ba6802b171c251401180022ed45d6801114c600345d8401180022eb45d88bb50f9a00541f68010802b002c5d3401180022ed45d687cd174e00445d8800b976a0cec4c2800a802729b453781b1044d00460008bb5175a1f345d88011089e0cea008c001175a2ec45da8b4500222e9c3e6828903020cec5cc898514da29bc5d987f30b6a10a41ba8bae80232e9c0008bb5175a1f340088baf176212444fd86bd0f9d002656c80090be100461fd8005007a1edc15180c7174e00045da8bad0f9a0a245d88b450f0e203c19d8b81146612445368a6f044e201443486350bd1003e5da89850de100365a287cd16d61bf2005ca6d14de2c7a004c7970f220f0a001c7e303d500064778009000a0a240c08001053e0cd406180bf0da500060018baf0012113c5d8800500020a240c08ba71412002c5d98bdd16a62bb44578515106e053c3b087550dde013c61186d1028206d40e284e10d9e003400787cb02062d52007c44d08960b94244842b039e0724255400d836a1b3c5d68005051206045d385c5018e1edc1248a23039e072410b873905ca12aa005c4310011000e5d88005051206045d38003053e1c6c19a86c314660372001c00500020604004844f176209846ec8d65041e120c1448801174e39a45d68e3d0ac2230c62180231766005c00585c30b7616cc2ad8003005600340f881f9040630840dd8f571766114c7fa8f8116a63f0c2278b1110fa224402a8ef31bda) (ReplayFast.packedGroup 3 0xf441483fb021214342ef400783e6001a006c59902ce1d1c04885bf0b6e0eec58d83b105de0bac0d9840507b205943a980c50db9000e0008bb517622d14004859902ce001414f82890302235403a8003176200240028181148e00045da8b5b147231e2001c44f14da249400186cf0022003428b401180321c4c24680310f0a1efa007c00500120a7c144818111aa031c00780090b32059c0008bb516b600140c08a47053e23740088091174e28ec5d88b4510a625fc3b885f300ce018c119844f138e09041238747109218f44b084050859004646e80090b32059c0008bb516b60a7c0c08bb1168a25fc3b885f3089e)) (q (ReplayFast.packedGroup 2 0xe0018289030200045da8bb1130a277c44e800b174d000e0008bb516b6000c531833b1761000e00488a10012001414f8289030223540638011001e0024002829f0512060446a82130422291c0638003000e004c227800d04aa0f2c0188068802700140048001176a2ec40c08a4716b628e463c4011975e) (ReplayFast.packedGroup 1 0x17562e945d48bb100022ed44c28001176a000c5d98a570512060431d89df1139))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040001000000000000080009000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040001000000000000080009000000810200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040001000000000000080009000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 84, 87, 103, 156, 174, 207, 219, 235, 250] 0x400080008008000000040001000000000000080009000000810200040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
