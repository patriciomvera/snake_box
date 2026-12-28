import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x16626c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459833) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x104151) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1b616c2984b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x111197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ea1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0x107145) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x85)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11518f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21642a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f88e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb5563234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xc21742a81d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6604c)) (.fork (leaf 0x15629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1131a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x20220438841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a26c4681d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45582d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1181df)) (.fork (leaf 0xf21dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c678cb)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5602c)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12581a)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1141b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x10315d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcf597242)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f42e83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39863) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb2362)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1dc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xc217c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b45582d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x128820))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141df)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0x12c828))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c436831) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61742d84b) (leaf 0x12789e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xbe15c2781f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb6565234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da394668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xce595242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21642a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1742d855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x121812)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da394668c5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x108139) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238460881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11218f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be3446788f)) (.fork (leaf 0x10915d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x122894)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0xd219c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3d877) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0xee19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0x1b616c2981b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x114197) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101df)) (.fork (leaf 0xf21d42a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x109145) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea394628a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11718f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6704e)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021f43d85d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123816)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x5702e)) (.fork (leaf 0x1c22844e821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b454831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x104139) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0x10815d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x122814)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x103163) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdd5b324a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108177) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd259d338)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b616c2581b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10218428821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4e01c)) (.fork (leaf 0x14227448821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758723e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f470881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xced96242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43685d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642a849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xbe16c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x104a07) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346588d)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842e859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8d6a236)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1be3446784f)) (.fork (leaf 0x10c15d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x112a23)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x107147) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xee1bc33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1a625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12681c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c416682d11049162e4538576857329bc15c8acb056916265358489090207a218eca710fb60c722c3ca7309a20d9a2c1c51f0b03085c288457f8a3e14420c2c4e1030915f653584d10a0d15e610b8516868b3be41a28efa8aef1c5438983048aeb13e45024573901223c22b0c8a50ac115c6388870f06091586451830483db07b4535455f8fb228644b3455d94de1abc3c04559857229ba15ac2b514dd154e536870b146a1cc22a8c8a70609153640489b686d30da4539454b8e1629d215fca6f05d20afa2a4c2bf14dd15062878a748a6329b40ba827a8a5b084415f452b857e2b4c15c452787fe0fec183450783ce29aa27dca0b14e913e64a78951060913c648b891d1501139e0988133060d13961cf839d06010e361c8838d0601138e1ca83930601135678d8f2a885710ac6ae44cb8856356a264c42b1ab113162158d56897f10ac6aa434d869a31c225ec34d18dd12a61a68c6c891b0d346354487869a31a21d9c3b318c512161d98c6089070ecc62f447f8766317223ec3b318b50ee61dc8c4488f70ee4621447987723102236c3b9187d11a61dc8c3c88cf046461a446587ee2f92231c3f717c511861fb8be088bf0fdc5ef445d876e2f0a1eec3dd176511461ee8bb087bf0f7c5d2440387be2e8a1d7cb9508060ebc5c3444b88062e0a223ca610d0d110653085c8863b297c18e416b94be05aa21fc09b087b1154091443b94e6132c19b836088731f5c4cc896a886f35bc6b88339867229ca215cd510626354a211c73d0e7e1d043a1830910fe220c540441783c629aa0c1ca630302060a206ca6b0817014c539440980fe01da1f0c95312aa0c121e8cbbb01162ef21dccc39062230ea1d9cc5718b2060653581810d2229b21cdcc47156a31221cbcc7318ea0d3e0dc8a6a869b319419d8c668697309c6128ab11801046608c8c1518450466204811907ee2f9c1f48bd907c22f241ee8bb9072e0d3c1cd83b307720d341a58f291e4e2d221a5c34b16ad0d361a68b6487730ee45b743b387662df21cdc39b17190d3e1a78b9c872f0f445d5411987ee0fa41db83dd07be2fec5fe8be917d62f945ea8bd717962f145d98ba502320ebc1cb8b85170e2e045ba826516e504665ca8119171d10261fb83e9076e30446098c01080a2fdc5f28bd717862eec54f8bbc880b30045f48aab17d5100e2018b7106162dca201c39716e90fde5ed833317b90fa61db83e1178d0ede1f483f7076e0ebc1cb8b9717322e445c28b8717022dd41268b7287ef0f7c5d343e987ba2ed21f0c3e107be0f445d443e187ba2eda1efcb9f062a2e821eecbad061e2eba1e8c34f076e2e6a1a7c39b069e2e2a1cdc3b307362dea1d9c3b907662db21dcc3b907a23c9c7928b4687a30d2c5aa43b9869a2d8a1dbc34f075e2e221a7c39b069e2de21cdc3b307362daa1d9c3b3076e3c947918b44876f0d2c5a943b3869a2d821d7c34f072e2dda1a7c39b069e2da21cdc39b075e3c8c7908b42875f0d2c5a8439b869a2d7a1cbc34f16ce0e5c1cd8f1f1e3a2cfa1cdc34b16990e5e1a68b5a869f0d3c1cb8f211e3e2d021cbc34b169d0d3e5ae834d94c62d621a5ca5f16950d260048afb00150d1e0048af900150d160048af700150d0e0048af500150d060048aef00150cfe0048ad900150cf60028a91000d0cee0028a8f000d0cce0028a8d000d0c560028a8b000d0c4e0008a8900050c460008a8700050c3e0008a8500050c2e0008a8300050c265328a6114f90c1e5318a5f14f50c165308a6514f10c0652f8a6314ed0bfe0058a5d00110bf60058a5b00110bee0058a5900110be60058a5700110bde526800a85eb27b400542ef925a002a168c7fb000d0b363fb8006858f1fd400342b18f8e000a156c7bd00150aae3dc800a85531a9400342a58d3e001a14fc699000d0a5e337800284df18a4003426d8bfe000a135c5f1000d09a62f4800684cf179400342658b4a000a126c5a30005092600385a1000908ee003859f000907260018595000107160018593000106fe0018591000106ae001858f0001066e001858d0001065e001858b0001065600485890015064e0048587001506462c18008831b1604004418b8afe00220c4c57d0011061e2b8800882fb152c00441658a9200220adc4e700110566272800882af138c004415588ca00220a9c45d001105461a78004829f0d34002414d869600120a3c349000905161a2800482870d0c00241418682001209fc30b000104f6184800081cf0c1c00040dd860a000206dc2fd0011036617d800881af0be400440d585ee0022060c19b000902c60cb8004815f065400240ad83260012055c191000902a60c68004814f062c00240a583120012051c159000102860ab8000813f05540004075829e0002039c14d000101c6058800480df02bc002406d815a0012034c0ab0009019e054800480cb029c002406381460012030c0a10009017e04f800480bb01c4000405b80d2001202bc067000900fe0328004807b018c002403980c20012019c05f000900b602e80048057016c002402780ae0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x131421b8d76898b1a546c244a98d26364a246c47f090610dc6ba44838d2a360a23fc6931b2110ae215847f0d4a350223fc6991a9d11b6265846d0d4a34fa236c6991a99117e264845f0d4a34f222fc6991a95114626284510d4a34ea228c6991a91112e22584a908c2313c241444b872e31ea201c403091a11fc2368c4c88070e5c63c43d188be19ac1e884510806112c34e4609928a19f4381867482bb0c440d9817902b9180e18786090c051fce187807d00ed199e18986668dc30c3c05a809500ed1a1653489c90d0a1b8231ec28102ce18f431445c78622171a31fc63f14e9171653782c50a5916361668a7105a217142c647f187e22b7c1f947e381960c3c04b8389043a19a215dc3f5154a0fba0ebca6f056e2b0415d41d594d2075455981d68b4f169c09540b3866602ca3eec51314e91f5628a8a748e731ce453647cb8e6a29b239bc73714d91cce3998a6c8dc71b8c53447c786261f222bdc3470af51f163bf8a6e8f871dec537431786260c5a3e0c82f14e11ef64168a708d4f0c440ae433b86761a9a274c30f00ed00be185802e83d307a45354351867a0d420cec33b03390d0e1a184e883cb079453541db83b629a23ddc1d514d101ae18a806a83a3074453447b983ae29a20ecc1d914d119d6188867484eb09d4536427784ee29b2139c27314d90c0e19f830284f309e4536436386c629ca36cc6d914d11ece3708a688f63209453847af8db629a23d6c82714e11e9e1a38a488f4b20ac538436b86d629ca1b0c36114e51e8e5028a748f031e04537479f941a29d23ceca0914e91e6e5038a748a1b143453a4795857629ba15ec2bd14dd14ae2958a6e8f130c3c301477d8efa29ba3bcc77914dd16161a485848b8b2c94415447993aa14844b3403b807629c42e28a6888c311e42308c2f0ecb309c61281388ec7084417382c08ebf29bc3c985ee8ea3074c534474586aa0d6c180465f94ea28d4385865e8e53034406683008e4b29ac0d98179082d1c864768b2511e51b961a485630b090d96539836106ca0cac02b83068d3b1a745c946878d0e3bba36fc6871dd90f461e88bbe8cd719ac5e746d394da026c17682708da320a453846cd9d92278c76546c599f21d1467d46c185e6116409246bd920e1794477880b06091ae6417882d13aa29a401d46b1903a0d5c47746a59a6e0bcc69a46a39a0e342467c8cfb19da2b5467246a18e6229b234fc1051552040a2d8c78b0ef5134e2698a728b1f01d4039841688f7034c2b582c083d707ac535446794da09fc13c4463901a11762db8826880b1aac359830485e70bcc53543f7846608c418043e98b1e29d21b3c36714e50ee635a86b706090ede18585b082d305a43428a688767225444883048737049c552812c869b0ff41fc8a7e823337141be8dc6822323c459688ec81bf0e6c23d834d07660f7462a83b908c6117408c83b707d20fdc61a8c37080a04445f48c251776037a088cbc317ae119c5f48c2502222f2a233cbe517a62f8c5fc8c0d182a307a22ec45d17e6119c1a58c0888c7119c1a58463181a308408c8c3688f70e5c63f439b9926324423d8c810736320a23dc3dd18a2121425e83df872e31f21eec47b0d3e0f7c61083dd08c6303a34fcc3308c30f7c60a8c1c87bf0f746058c09080a0ebc5f743dd875e11745fa43af88c21a7c35083dd07be1a741d746a187a22f0234fc66b17a11a765c7805517211a666a1833f1a891a566be833d1afd1a4e6c5881d1b191a4672684591c951a2e5388ec113ae3afa343ceeb0a423ba233bcf0b068e3c32232cf1306923c52231c45d17f2119433583e917a91176231867707a2117233bc66b17a50e5e639839714de1ae463a427184e229b2339c17703e207aa337ca6b03ea011c283466d94ea15c42a88a048cd72f2c04e8bcc8cd3020403b41e794ea282c50688a70ae1078e53581e3014e079a333c33106aa0c5a332ca75112618fa331c96b163e25b2307ca6d0c1e198604983068cbf29d45028b2f141509ee13d8a6c8cbb017c031825a8cb301c4034825a8caf144453a465594ea28cc4a38a048ca70fac0a283f08ca3103421e8a728c9f24fc4a083048c9b1b745344647809e0d821a7c34f0d6229ba290ca1d0a4229d231fca19126a283216bc79705ae29a231ecaa104bd18b653481a50c5729a40b381f103b118a6140816704c1015602a8a6a8c4b02fc06183008c4711dc23a83008c3313042618a7e8c2721f444383088c1f09c413b80a90c1b0a0c183460581120412300ce9f133a3a822ffc9c7100e26d22feca6f05d217ee0d0852a8bf328141c383c5143a147c50545798a7215e22fac6ed0de22a022f9ca6b14e6165c268857d06c2078c0a185f1814e0c1a2a8c8a90aa117be53786a90e261dea2f6c7090e0e17a640283048bcb229c2f245e79de2150c77945e5900a23ba2f1c635115223ba2f0c7930ef5177e55b81e88bb3252c4a483048bab201c41345d386ca29ca2e8ccaf1989173e67c828719f50ade15b8a6e8b9729ac0f68ab90a0d172635485c78cf619d22e0ced306863b522dccacf056d16be70984011c29143e1c3850e8b4f2a8c09345a59bd237ea2d1ce590682396a2cacef50b29168617481268b3f1cec536459794e613441b24345868a3bfa2cac3451df9164e4cb89951501164640488268b1f1454566850a8b1b) (ReplayFast.packedGroup 6 0xb9c05c879496af0f445978c9708f92d5649e879e96a70b4c0824b5191fe23ba083c1071536042a5a7c083050609825a6cdb9169736646d14b4999522ac43768a68968f37446cc884c968b0d1442d859516492c563998b150d412d0e06382c50ad6075a58fc4d109be202443ec9c71375037e597887d168632545a08b1f01bd2d0e22580de96832ac46404b3f9cce25347344b2f988e05a46244a85950a29c2592cf0908c92c7e1ef83dc960f29c42db8463058e1b42582ca75160728d44a384fa95fb27fc4fd8986808b0114018802e95f710c42198a7e95f306dc0dc89b48bfb29bc05c85fc95ef28d44a38a0e95eb0cbc1fd82ba95df29c43eb87c105a22592576c42f08512b863e8896695bf032406388ee95bb013c56b4ad9927a283a56bc035005d010e0188043005d2b4e53781b705d20ae2541ca830f812b3e1b98306959732a41038caa957f33e43a68cfa8807325c24643af9be6381c70e434b875e0d2c20144d5807616fc08243d189aa00ec1e84abd9b4636e255ccca90dd632aa55ac10900660412558cca903f232aa556ce7f1d252aae3a78308954b333c66b4a9f866e14d41fa4a9185d21562547ccf90e9e33ea546c9cf13692a2e1ac835306012a2610d821d06012a1e02381e4950b357c3ed8d608e8738ec21a8e3c8e7b1cf43a14a8396021ef2521ca6d0e7e290a53ec675060929ee17481228e871d0c5404a799c16388203cc07909d129de028892e94cf10144da45fd94de0b242fe4a6385d629fa530ccd719d9297e3058788854b259c152896e94bb29c44e38a5b8fb209ae3d6826b0f8129664e3893313b9295e53a821f149f147c2864a4d94e216fc4ea87ac93bb25744ee4a4584ea2adc13b4a438d1a1ce251cc9c11375288653a853907d1287653a85390b05284e3bc8b110f892836536828102ea256a505c1a90601282622680bb0851281617282c093fb1ab435483048d9f1b2c367896693db16dc1db49eb806a18124f2ca6d0506024c13a49e38d52171a4eec96f12da1f5c3408308939b23ec4828592939724dc49c8304937f1f443e349b18b3e2c3c39b49a9807200fc08549a78a72150c3d149a183f60804293495d9332266c184495b94da09e4553827a8bbf29ac2ef850692ab147c290879a929f1abc4e489bc8c0b0b4c302493b946a29b2497c035018a068c017492d94ea147c11286568b07160c53a492b83e207d4293492988e611c4180492783a22aec3a8492583b6248e0f881f5060d24861ae835f0601247657f803b1212181248ac943128a0c12484c90914e1244e0868a9d020d24467518828921f39ec747490d9cda39043fd48e19c3238aa46fcdef1c1121966f78e02909f372c6f0484d9b3e36d2425cd9f1b751a9634c86a4909333fc68a484599fe346a421c48719d120ee6698ce89067334c677447d88fa33121cbc39719411a2e6438ca08d130e5c64d448d990e326a21bc437109e373221bc437109a36da21bc43708a21234343c4bf1acd10de21b8da088a31a1c228884b1a591a1e33b88491a2d19de2d888451a0116c6243884319d5121e243883b19a9121e23e8833198d11f62348487196111a61cb847d19391026187801309c610221cbc469072e32220dec1b714de06940de85b114d1172622c892080ef0c3c05f807f045201da2b7c311128a1c4c2e444e193d61a2222dca4712450c8e22d83228643138419043818ade0e0214dc56f05350ebe1d7886488070ebc60c84030d1630b2234c3af08d219dc60d45c18b821a1a430c5c110c1216642c886091b73a7475748d39d363aba466ce9d1d59232674d8eac918739d474448bf9cea3a1a45ece37102d22e67088e24916f384471148b59c1e388a459cde91bf922c66e08dd6915b370c6ec48ab8ff236aa215cd210855223e691842a910b33dc685488399ea342a440ccf71a1921fe6668cde81bf037c65e487d81be32ea432cc1908d10ebe43283af17e121965f68c0688cb3c0c23244bd9e021192242cf031e0d11867808f0687bb0f74652444b87ba328a06fc3dd01be329a1efc44b19150f7643283df097a121423083dd18a521962258c8e90c7112c64644659e0a11921a2cef706891a1e773868690c33b9434346df9dc61b7a42dcee10dbd170675e85c090b33aec2e0482d9d7220b242bceb7105920a675a8828902f392440b48119c8e2042429ce4510a61a4472948538b463982427cdb3109b10dc6ce47f99ada1fe234ecd6b0d3913266b484c88d4b35942464437897e1a4c34a8d63086e35ca34ac6951b011a4e3498d8e885734cc215446d9a6211b222fcd2f08bd1a666958450897f212c25f86991a521a9469c46998d32351a425cd13109333f4422cce71087334441dccc3106732b4243cc9908fb0e5c64244699856100a1cbc68b072e121c23e8c4b185211a21cbc39718ed1a2e60b867797da300a1e8cb8107a113565bf83d088cb135423286771e2111962328f1889ab135434586771e1d1a2e2328f168b831704768868b1d8d17062e08eda905b20b4767868b1d8920b62e08ed8905320a4766868b1d8520a62e08ed6902f205c3488e56902f168c732481190221a4472a48118b46398a3fdc7fb0d2239423fdc5a31cbd1fe63fa87f7086e35ea3fbc6951b111fd63498d968d3b132c33584371af119ae34a8d8689971a4c6ca44c98952))) (q (q (ReplayFast.packedGroup 6 0x2f3450d80890f2e19145344c1d860a202c60988ee979b29bc5ef8bcc9837300c28184ed0ace065460ccc130bc9300e2b48a6f0c820c443218305100a140c27b84ed032a2ff45ce89431805305e5008a03182630443218bfd0aee2014601cc030f8d304e0448c0c98231794477880b0aed2fb632186410609191653581b314de19043908a1308b20bcc608809d0f12022c60688ef103a29cc5f6864498231164607ca7300a62aa60918aa90249303648488ff0789302e537864317c930260b48964980f1f6c3ec8a9c980b28dc5074c038fd62ffe19c82ba97fb190c1888641060a1f6c3e98a9c97f70fc456d83ee8fb71f6c5384a9d87922a741e14bf994de27f42f04be58356065c5f28a6e97ef05ec5354bf580a6165a5f9c90911dd2fc604d83f097df29ac2d3864497db0bcc22c85a794e629ac02584d10ba6016c2be40498092169a5f3ca19126a2f8a5f2c78b13fa1f0a5f1c969161625ba5efc70b146a283a0cac19517bd2f863f587c697bf29ac2688a7297bb131c1a64bdb94d6011c17181ec841f286c5074195832a02242b385690a9e156c27684ff09ee14141074bd99286119a5ebca6b03d22a540f54bc985e619ba3cbc16305a60962342c63b120e23ba322c0530be5119e40289be841f2ef432281c397921a9c5e886a714de070c3c58797172205a429389c9041e24f44fb8a0312ce29c4404855f0fb623bc4848b88841f284c17984670056163a0e1ca6f0d5e0fec3e1877d0e1603541798467069a02ac0e1860f041e1a125e4ca6f17b22f243c58bd697b301cc537825905ae2f5c53482d2979329bc37f809f00e60fec5348bcb0f221f141798a6b124605c43dc8bc90a0d2f5e0398a6f0d5e1f0c5ea464594de2d94039864517ab1c2c5e6ca6d02ba29aa322c073013e2f345e380a714de19141fd8baf0aba139c179839b0819029e5348a93059e1ee41a680a7041a149a5e3ca6f179a19141fd8bcb175e157429384e705e62f3c5d64b6596ca2ef60d98a6a96cb1a9c5e88a6f07f62ef45b28467178e02ac1a68527040a29aa5b2ca6f16ca2f4e3698a6a97a3058c5344bcf804e0e6a5e5c09f00e62f2a5e6c09f00e629bc5e0878b0f222f2e0da81d9014e149a5e0c2db04b12ef63c587971782190c1888641060a206431d86450f2e04244898a71121200ec3e88bbc97832e442734bbd939e1eb20cac0890622159c2b48a6f0a9e156c27684ff09ee1414250849f092a098c5348bc10d4e0ff45de80d9832a03545e38a130c8a2e3c5e580ab01b2149c015839a979707ac1718a6a977b29bc1a6815914e2275c0b489350abe2f2c5ce86430c822ef41824bcb978a07140d588a717792f162338a1313ee15dc4b3880b0fb62e244848bc49793009c2934bc788ce26845354bc5940623ba233c2f303d5035637f870b14da119c13f80d504b92f0e01c802703d1055e0aa815714fd2d8653782f305da2d845094bc184c629a41888a6f030201cc5e08bb784c629a45388a6f0622275c50d868317762eda5e0c25b04b202a416b80db01c62e743218641060a2ef453840e3977e29c41a6815902ae1c8422c852707f629bc071804714d5038e273806b01c60e6c09585a705e602742a94bbf94de280c2a886ad0f852ef64028b83069a055c19c8ba89777190c5dcc64115c30c1448a8ae0976f286c53786ff0f160c443e18a6b0d5a24d45d58551141d2ed648488ff07812ece32186410bd12ec618284f90fd62e9e40287c6935318ec32289a884c72e9c2608163069a0b2c13180d70cdd2e9e5d386a70a4e2ebe0b88a6a975b18ec322813302192eae039815d12752ea65398367152e0daa5d3c15f0a4d2e9649a8a33141d2e8e0b081710d4d2e8604383c4973f049c0308122973b190c2a84b9b946a1e8a5ccc383018e11245764b9788aa026c1f54b9594ea28d40f34b93920e23c25c8c259015a09725c7c135026e29fa5c6ca690d0627243d7457594ea28d42ba492d94ea2e3423b892d0c452e3653a851f0fba1f5411184e2925b138c4964b8b877e2b9c1e04b89870e2e1e28f83c08827242422c841311ed2e16535817703e207a25c1c915137d0f7e5978c9714d629a46418ab107be327c65948bd8e8622f2486cb3f0e862432488c6cd1221214e3a1885290c72cbc43146a5950a1a92264ca85099119de59783d10cee346a34eca850d3922ae54288aa88972cbc2254b81965e0f7a1cbc3d1165e0e5a1eecb2f07b9210e59783d1108516c659783d10b6110de1e88b2f150a10dc6f0468987a22cbc3444b7f87a22cbc33b8d1488fb2cbc1e8847c88d32cbc1e8846886972cbc1e8834a890f2cbc1e8848719dd21fe06f887e90b31b3442c45c18d9a1702430c6cd10c120b6366882c90af1b3442b48c3967e230a45fcb3f117d20463a18810902f1d0c71c881696fb2cfc7384b7b967e39ca319c6330c6e0c125bcc133006e04325bbca6f05ce17120dac751007207620d8c1b1036a0c0215eca6f057a2abc2a44b758b9e341a5b9c4550252049c04b804f06012dc653482c9035a1d425b7c10b152604225b6c14d060d2dae53486e3161619325b4c1e5158607b25b3ccf9052a33ea5b2c70b0ab92d8e53a870b146e1e8a5b0c70b14d92d7e53782c503ad160653a85390b010ebe6f585af075d2d7649a895d12d92d6e17282bc96b31804754479594de) (ReplayFast.packedGroup 6 0x149c1e141af835e282a6b3c8490d4901de04c838900ed35864cc8be2954f0fcc55383f49abf2fa460a876508d1353e31d8d4e9aa30c1461a87c684f7183413d4beb9aa22fa65f480bd17d5357666c8ced1a49346e04d8d1a9ab720446de4ba7913a2e9a6acc807101a0c126abc539070e147c2a08af30b0535564e3896e9aa71bec37e83049aa330541a54d4f8f261df26a6c16912cd352e0998d349a930ffc04887f09a8f13246a2cd031a31350e1c283009a8302c41834d3f870e34fa296ca6f058614b269fc52715ea0fc469ec091060d0af610882bc899333dc26446a599ee1a92236ccf708d9223e67b888e885733dc215443799ee10da69dc5210f3d34e64eb8a70864f0e1419383169a6f14742bd4d35806e244a2f6c80b0bd934ce44f8c049a630b0c6574d2f80a629ea696ca75113e1e8a695c225073e025c3f94aa59a0e1a8c3628aa49a53014c1cd4d278a42286c12c46ef99521bbc6554d258b9e340a08ccdc51b8e04645674b0198221c4c5f646e38dc62c043d94d23867a0c22690c2db1721346e17382709a2f25142e34285850a09fc53f408f811e04b268acdc50c26371a689ca7309b2343602983609a171a3c33a4d09901230ba680c405077229a45378a6b0586075a67fc641077133f61c587a2993b29d449e8c9c99ef349c16d8d2487bb0f7464b8c9e99eb37741c58dda89bf137c5394a7d922a29f2677c6830fb225964b28b3512cd33ae2908a19078933a612c80db04b50dce1b98a7299cf148427584fa99bf0224169825919ab2b2412b491d94e21e9448e87c099a724f44aa4bf3885e2fca668c141028a0f1a663c8ff121230340a683c0998b29d42718a4e998706bc56e4409982e102265ec969163a25b2462c09d0672231422a83ea997729cc029844f06c132e60fb81f314fd3176183860d010e01b6036806918ba02ca589c9bb162626ca64acc830d1629a46598cb51562325424645b994de031c1648a6f0b72156265bca350df2286c56c4cb18f9e0ecc3e34caf84222812656ca6f058a189415b4ca7881a105a652c08904b1328e53782c5018e0ada650cea710592a8612f8aa104c132764498a66993707f41028526993329a4161862c99270f1c55083c895ab14942bd4a6794322c6a442c9c914cd2206442888119f233ec6788ce515aa338a648ca1b12cd323e40d89b4991b0b145bec21f05812c6e53a879b16361e7a5bdc0bd0f85230e2678bdc917b22f44614817902e230a45fc817117d132622f84c88897112c65b43dd87ba32e2461cb7b11851fe65bd8e848fbf1f7c70c8e308d3b1a7454287f91b59214e34e8da890231a746d347df90a62df22f9ce351021137e26f8a6a81932fb453780c91521169e2d385f28f9b1f7c3e6490d838a24325c1c1c51705322e53a822117352d861748b60991302845d54b5596aa29d256ec0b715b904f609e80dd07560fd2503ca75143224d4503446388c629c235cc6b914e110260068408952f013454b4bd9914e2f62643cb6914d51b9626782eb0dc932165098a6e98ff1bec33c86a90ce92d265a48caa8d17218c3454b15962a29b263ec81b10320c1263dca330f3d31e651b879c98ef1bfc3cd4c7594ea188c2864c73943229d2638c7d914e131be719881098db01440174c6b87c21e8a634ca71139e16fc3d64c678cfa19d2632c94714e9013e027812a98c7087c162825c8853113c21440cf8196033c1804c6182522a540954c5f917a22fa56bc80914e12a5e05b81a315ad04b60948a970259317602f806304b9316e70e8c5996fa38bc4294c578f263122522c021003229b4306808f1489315661c86b08beb32a42fa8caa98a732a41048caa8b43014c2d04c51948a29b2034c06900e20972036c06500da0972627cc410d813136384870706092d6673b8e7f1d32236c42c8345164a165442d8b5910ad289651287a6989729bc16b8c498efa2c643e14c478fb61f1a3e6c9cb0f9a1f1a486c64f0fa61f1a1bdc37b14e52386470890c988b1154029812a98871a142f4c80b0bd131060298a6a8fbb29d42868aeb0fb92f3653581b717991bde32186410bb118d631a860b0dee30ca61fc151060d30f65368ce30d8a33b46814c3b8ce629aa61cc8ff14e12c2647b8b0911d930de1f088190f8d1836140860c986b227445083049867228430e87888d4734243518ce319d92b6e539836715b6174a618ca330c7d14be53682e7050a14bc04d8276985f224c5a84c2d8b660eda615cabf151e0c22614c0cb1841309e01e80570205309660b89129847082c1068a7e9843025c2744c17816a02dc1804c0386560d42322ce331d2e2044269cb7b1d05065619b82ba80eb06542b3856914de13b427b850314e2305c601893509a6301c03a8bd089a729c460181950622159c2b484ed09fe13dc28285030c8a307c4498a9d062215445378a71182e2f9453481a90d4e304c188855117ee06045f28a690352202c44f89fb11e211641f883f50672050457e84d3175d307e0448bc10f2e2efc534407582d201d45378a1313aa0bcc4b3855f13ea2a74390845918260584477881d14e629ac2d384d1060e306e0a0814717512f36268841693a71e3c4e987a6975f060404e809b175e2f263508bc9060d191660d8c030a0613b42b38195062230742b3856914de24d428184f709fe13b40ca8c170a0a)) (q (ReplayFast.packedGroup 6 0x3bee27c8be09d13078c7444ef991fe3bde2f4841c9dcf15a405c8ee69deb2fc4779c05314da3bae1768eea9de305040a3836c811f04c40474bf191262fc2777c141028e0d8a699c70b122a34ca776c0dd06013b9677283609dd711547124ee983660c02773c1b705d23232772c0dd060206ec2d341fb83f608041834d9f938e24cc6cf4ee38f3a2cf43cd4b7b85662dea770c78d1db718ec3e1465f94ea24d432f4d039a0611b276cc74d1a460a52730c2550482150228dc51b1cc13b5e144819c936326c45364ed580d20c1a581ca750e162c0a6afcc011abd3b4e6e988b29da31a9442186c51acd3b3e63887ac91d323a43bc4ecd9b9e3b2e08c83331a2932b65448cac9d9330ac18a8dee890b025c3f84465890a1192095c09102553b1e1fb8eb29d8b13e45ef4eb381723aca761c38714ad0af653782e5057910a605d84288b7329bc0d685b89d83214c6de4ebf806e075269bc22f0dc10b7616e8d36984313946104add95ba3af664483009d77272c233830497e3286473645798a3e0e1c2bc44bd8a722fc222dc45b0b99118623084bc9ce3087c16180cf819e39c275cc3870afd34ce50c8d329d6f30f42744eb595e21432759c2c9034239c2757c34b09193ab66e98cc896b729bc0d08b5a9d47147c044825c88f7068423d4df79b3237da750cc891bc139b649a8bde9a4b333c66b88331a4937e67068e209bef212c6eccdc11b622132352cccf0b62359c6cb86a48813004c00a8408996320140e48cb0986f06ac0e28c368f9b06ac0e287cc8d3b223c34e4dbb88561a72455c88f1155347e21588aa890b376424244619bb21182459cdbb1165332e6dd8df8999336ec6fb444b8896332a1eec3dd199511b668f846c996b32d46644db5947a150c5364d919cda29ba659ccb314dd143e2878a749b0336d45344d579b0229d2695cd5714e924360d5890c970706ac5c1471784321c5a37ac9390de9322605a8d2a864f0c6419340a381463222383c70712721a3c4f1416b82d205aa223c169088d19de33b8d909d3b00dc09981f5008e01aa717cb8f1c5e29fa024c13300913a6e28f8cde9d1f0c9418b4e8989ce049a03dc08d00f534c60d08d309cd3068c0cf83008d4b2dfc3524d5d810e02ca33bce691ab9132633b84c89d0f271c3ec8966857b29bc16182bc9d0b2e3c4894e83999a20ca6e8c8ff101223da564cd4b0a4d2a4e72f8ac88f73076454987b887bf0f7c6644c95992a33226e0cdd11b81397e4e386b50d6e356472f4e8185e61e0273ac64118f939a67348d029ce72024660439f88aa0e7a738c2e905810a8e15187789cdb18ec6594e698d8a3392719ce330d49172603f8c2088b7116c2e44e6785da048a732c09b05da2aa2731c7f91d2d38ce6e588488deb1bd47194e618a52150272bcc8314d229ac64b8ab11cad34966c88d249cbf193c4dd4e5b91fe20244774e5985220672296c2e50a59347668e846c99671bcc3c687c4966f32cc6644ac9936e2cdc4d94a6794ea24f4533439f873e2b22287c51f0a1d373e6e78dc0887f0bb421f46038c2e180a72bc48d1999395611182250601394e031807117f5107622c841d11ed39460b381da9c9b00ec3d64b7794de02e45bb4ac9812e0faa139cac904e50cee346899b0d021cfc19d4e4b84b62acc12e4e49999a33626e5cccd1075198629386609b13362453a46df8dbe372a723cdcf1b8237ca5a3cb471b8139163ec8d549c8337bc19e8c2a9b2333646c84e3d899238ee66c8d191b23338c61e8ced1b2138e67038c5a8cc30fd41f8832b0cc113a668c84c880f701ec2744e3794d207d401e81d49c6b24cc43e447b8586087c23d4e338d1e319a718c09118c138be171812694b328a452c4e2b989a32126f0cde10601389604d8aa89c4702e41628762886f366421b484f909a213a70cc7cf17c1384640489bc9c1f28343074c8b843e08446458a6c9a37346c5364e0994de1abc3e14e039266253a6fecb8f07350ade10c870b056e0b0c537447b85d211ea6fdc82d16892d1e6d88da51b722d1a650cea91d2632845a24def99f20a5467d4de994ea0e3c5274de786660c2257bc68f0b8d226644c8af6808300c40204de58122248a6f0c4e50ccd377642d8dca96b3179c5ac4b5796ea2fa45ab484f99ea213a33bcbe916ea19da459ccf51165169667a85a4872f2fa41cb484397d22dd442145b197d22dd42d84ddb97d21a225bfcbe916ea2dfa670cbe916ea11f2234cbe908d10d2e5f4834a999b2dd42e8448796ea2fa4243487f96ea21fa06fcb7501be33346704dd98bce0d126e5c5e70b29370667a8de499972dd46654cc996ea33226ddccf51bcd36d616581f303b1367e1dc89bc80830104017443796ea33d45f48db1086d2d162f388611689365e2e78ce29b2b29d41f4822309c9364e0b48969166e30226c8cd05199e20ea6c7c0891a4d36364e486af1369362e4e38a70908b21142644d89928e197a63bca75143631da6c3c9c9137136161c58893078d360e4e3893d136936063ce8b3919f930fe0378057187d35fe2298584998324f443e45e78bce3bc451e8ef28bcf179c53646a399e61a8a5facbf514e5326e4d08c9b06990a5614a8291060d32fe0d38a6a96eb32fc10c8cc0844329b46728cf116e908661108a6f0e1a08645364d7d86620c0238cc4d31d2d138627087189417) (ReplayFast.packedGroup 6 0x27d44ff8f6d1ef713b42828d4d1ef13afe75f83069ef30b4c6524f6d9eda29ca7bbca6b12460c1c0bb8bd69ed31a0c6484f659eca140c27684f70a0a159c7b38f6906020fc403a8f7588b20214478811112120f127b9c1f11246139c7b8c08516dd3db67b68a6a9763227c5d84f6f89ce3d8403a8d35860e305c69a4f6d9ede11547b64f6f8ad229bc7b1c6ff1ec53cd63a28f3483df05d40f74f6d9ec2140c27b85051ea63d9c03a87450b9104062a88cb681ff03fc08087ba811b0bcc5fa8e8880f3023403c4f6b943624545074f658122025c7b2412b826204aa7b4c5051ece0ffc7b24f67812e10222e4cc17152e17241804f6580ea0c027b0caf31ec2005c00880151bc229ca7b1ca1b1eb93d8607380dd14d63d7e53984d11e6f29cc79b4f5d913e2e923c2ca6f0f0a1ea43e24f5b94d606942688a56989f0b4c01b869e972f18ec05e82d317222de41834343898e0d0a5a9c63b017a2d4a392ca6b09a2014c3924b3b989e1f1243cc539172d164653889c70b2115362a68709967626d2211c70910f2108a2fdca6f059217ea7acc1b118d93d5e40488f1010a30321bdc86314d6325c64f837a99e7335c1108cf315493d564048b929ea7007c00c80910a4e0fc2033c07100ce0f0a6c3c34f1b0d02ce1ff8091026202ca33bcbeb10c6327c59b8cd9090e19dc2644b459d52215c5a24f51877231227a7c42f08513d364e489b49a5f113c0698d2e9c6304c47184e67812a399a3dcc7b914d13d2e60a87651bb52b8e539836315c60da2565ca750aa21e6a0ffcca9195629ac56581fe973729d43858b9a9e9302940558bd69e1b28d46da8a6d1e03026c3294ea18e161e8a32aca75113e1952696ca75146634b2692c38b199b0fec54e4ba38a4e2a725afc21916bd295e0fa804b0bbd289653a856914ad1e5653782c504221e52480cc01182a1d94352484592022892264cbeb10c6327c59b848d199a349466785b10992365c422487b8a6a0cdc1cf87448e131cf443d842286ef1c241bb8c55174612c62588f0297471c245388357103a0ddc44bcc2f18aa29d444a889714e223fc3ec89d5165a1174383867b1e0229b21bbca710c860ddc65887090f9b0d6c644862286ef1f34449864314e20ddc5f347cd94ea0dde384835706ee0d6c3218f471e5211641aa8e5500a6190453888ff103a13444e587d913aa296c7868a831d420c440d98bed1e1e1f3419c830906c60ccc5d18ace9e8f0ecc1888ea08877115421d4f45824e2fd42734f3f81e63cf2567c37d159d3c7678e830097eb3cfc5fa4f4389f2342a78ece55182e01ea53dca7b1e393a0602985a11d02049a7a0c5d31e7f050c1b04edb8f263b6a58cc2f316313cf605b802e8c0705d43014f3b842e338a79cc5a511693cce17885848e131c2432fce2b0cbe29b278bc175060d1c263848ef286eb18341ba82848e1329c44ea8f3311fe1f6422e856909a2014c22a8c891e6e3c241988ee90e0e2cb47878ebb0e1232141798f169e6f014c22a836083df069449181ee9e6b330c1804f3380a63cbc53884d11e0611547158f091e6329b43838f129e5f29c44ea88ff0fb211746588449073202ec5764cb194ea224c5f3ca750fb219945038be7126a25ec65885769e0729c44ea88ff0fb21174449889513963c0a796cab90dde0c22531c2e114c53c0e44b8a710fb23c0a795cecb1d591c9617687249e53207461c88f699ab0b6c66a4a5b94b629c2677ca2919dd3c9e3478c7e99df27546774f2598fa380a791c53d1afd0dde1bb8e2a8c1f36d4307406d8c1a01b4183437794da3c8c1bb8a669e470ddc790c89314e931e653a870b18f107fe0ff83069e3f272449e896699ab33545e04c3194ea2234618445d94e2202c22e40af815e095a78ece810245348669087809e3703dc5c84f1981421d1278bceeb0b4d3c5622a80530f1613443c08b7b05e62aa404b8ee91d11270e4e189bc9dd702445544ee983763ba2541ca8314e12c660c0841688071e2c5e043bb8f161e02147c293051e0c1a1bbc3a900a63bd43ed84d10776156c2b38af30a9e100c40e8eff14e2275447f87c108aa32243a28311165a23bc05e851b06ee0d8c19c8f0e88072c641dd437b88062d0459b437780a60dec1bb8e2e9dcb190c3208bed076631f43e34b1989a2014c2b384551e1215a46448e2b14da29c447f89d50fb61c1c5968f0f11de17b464282f3163138ae0298eea96332aa40488ee50366169a301c1ff190d0eee1dd84770c06184e3a28c888c071f6c1dd894d14e227547868477027e014c77a84d1182e23fc7818455191210fc784830114da119c18581bb005e1c1c626803b17da0c1430186130f610eee77a8b191dfe0eea58cce2b1dea014c22a8a2114da1c1c78a47338e661f2c58c8a6c9e2b13444e487db14e22cb47848f139e1e396a788c0dd06c138ae7738ef507d2014c3ed84d106ae113c21480bb139224247848a71087e29b43838b2d1e1e32ec486c3e302462024231890d05e638aa787c6430c823aea786c67f133625aa309c61315b53c2e0a0814706cd01b6041806c9e130ce41b04f07829a1832782c53314fd3c0e53889d5165a19ec38384790b0229b2596ca71165a22541d985e908b93c0678089cb08f13c0610b85390a813bfe11182250e890eee1dd83a90a193bf63c58d530f85100e34584031969)))) (q (q (q (ReplayFast.packedGroup 6 0x328277bc6ff143613ea650ce8b0c0232822bdca7306ae15ea5d0c04b0a0d2c5e53582e90cdd15ee2688cba8aab15542bd44118a4610445d049b78bbe07ac0258f16805707ac01584168efb1df458b87788e131c244db4eeb9632389655d81e49a6f021c690c3ff078930a610c870b0dfe18a4536407f80fe30a2652c45908921c8263cca730096309c5714c3f927a363213dc27b14d9303e53786ff18163bf25b1ca75113e31e459c8b6297ff245453a4bb98716224c6494b7b80fe34da59dc683143625b2546c6af1519194604d8650958716bc7104a958a42147c27d463d84220b0c31e4a4588b2113447849a98d5e29a24b8cee91e7a0c0235ecf6104ae02c40548c868cef0b1428f821f1949197610f851f172119663e88be0873f29d437c8a3509f504b609b8445025101d603a8a6a824f19dc274411796ce07fa03aca7100ea01ee2828f6680eb348403d8a690ad229bc2b3812700ea04c432c8643017a19041cf8a950ad229bc37f81b31a421414579815d0d4e29b40c080a309f23b1408b871d0e721f2c179809d02590e7e18885e900ea0214690850309da14141cf46598e422d8422c8a7300a63baa1cfca9506df197432c8c61181a1072093c07b14d215a4537812706ee29ca093c127126a045a093c07b14d2049c2b48a6f0a0a13b40b48683041e34842818567073e0c4c1b784b715860d3c3e18f1501ba3cda1b7c12709da05a403d8a690d0614145b0840906dd0e7e276816900f629a4341850516c21024774836f94e61d141b741278ad229bc2b386410c8605a42048d2100f629a428184ed09ee14142a7855b0cf61a0c48a839f17da02241898ee90816049a204c45514e50e7e08b807b14d219ec538856914de2d845f6839f17b1049e674825b155219745ff86430c82049c5f6436f94e6014c2d3865d181d083e16d8ca4822f022454a807b14d213b4282856914de100c538807b14d229ac690850309da13dc282856914de159c5bd86a9022e04c4059807100c63034522870b1676082605e86411dee318208bc56914de29ac54a8d2109da13dc282875f0ad229bc03d8a6916f61aa43568a7113aa29ac6908567022e286c205815382a62d845dc4153841e286c0a98bed0fa22f644bd897082a7286c39084591c4a04867368a6c822f159c2b48a6f09da140c6908a7116f601ec534834f14d62a54282854f0ab633a408b864116c22ffc205411789da2a542828ce900ea15a4537807b14d22dec35486ad069e29c44ea8a6b0d7a348428184f70ace153c2ad89fd0bd20c4c5ec8c17081626a41cf8121022e104c20e8ef908120f140858cc7060205f40a9803b006229fc36c8307098e08241b749a99352049a3afc25b143639b43af4b3b8e422cea5ffc72108b22dcc40e85a696e729ac4778c0d1186326c283439f881613dc19c8a7309a20d843a287eb073d26a65358459082610743908c0d198e05f40a98a7f098e141c0f189a9060d049e1898c1714d6049c0118b72824f049c0998a6b1d120a3c2638b8e96f729c403d8a6913aa15a453787af0b6e2dec5d8c9f70e2a1c4c5704b7b8ad229bc3c08b7b05e62ec409880b300c604b60968a72976315a43c08a6f0f8619045bd8a7100f629a44ea87af0b6e29ac54a8d210a0613b427b850500ea2ec4179864114d227543d785b70e5a29ac5b980b10152321c205472d8c822fb453e8bff030229ac39686d297ff1c1c5364bb184b6286c107875f0e5631fc5704b7397b20ce43e8831303922ec45398bff00a611545b98c3f15c51d7e536809b18a1083e37f820e8d7b34842b48a6f0ace18ec03d8a690ebe3e1c38a86bd14e13e1e2b4807b14d229bc3578eda811f0bb40474f8380622eb259dcb3b14e53d8605280ab190d2a565358f610a0a2a5400c80751ede01ec5348a6b003201d47bec50516c202f47b38ee9060212e40214f6f9ece04cc6994a959ec23dbc535807b14d2140c27685050a9e156c7be8b6105c62a5405e80891ece3ba47c18f8594d6149c1a684c71e913e0e1e18a7308aa13447188f491f033bbc1834f7d94d629cc22a84d100a6163c6078091012e3ba43a285a69edf01ec534856914de3db6539837714d53d9655a85269e2b02241e08909160229c2690c56914de01ec5348a03114e22a44fe889314d6022444f850309da13dc2828a7309a2014c22a8f671ea601d43a2828506c20cc460b8f151dd20c04744804505e634841834d33982e0c04026839a80f701ec5384ba994d60c1c491836f81522f5a142cc1b153a05440a28ba8835f0dbc14240ff81121e5c79a407b90123db42b48a6f01fe3d8428184ed09ee141404481af00f63db4620c5670ad229bc342808905a602f428284ed012b2e44564407b981a107461180890c8202f4321879714e63cd4204809500f629b45cb8d33153a05040a38ae31881308e15d84bd1ea629b45cb8bf102822a720d7c50509da3db42b3856914de03fc34282d301122e44751850311de304c66380711edd03fe16985671126227c7be87db1f0222a42b48a6f0c76280c4538bf909ee140c48388f108b23d4c03a856914de18ec7b68f610a0613b4282854f0ab602246448a9d1eca010660b8b91171206bc1fe83f90a4e308c020849f01fd3e064498f6d0a0613b428282d301123a8c6928b9100ce3dba7bec9c71ef93dfe6448f349efb) (ReplayFast.packedGroup 6 0x1dbe3b78a6ea0031f6c3d647f395121fca2cbc1a1057d15ee4a38c8a828729cc2bd8357089e014c0a185969fff0e2c1ff83f29ff729cc1988ffa9ffb0fcc15d809d1b6a1a827fdc35506c13fe61be8a729fef33cc68e45d5938e1f442ea45418cae2bcc2a045e3920e178a581c5210a3e2c0a7fac019004231723eec52114361f727f9c16908713fc629c83870cc1226650c88989cb30ee44d94d518fd635422d9ca690b662daa1fbc1f102ce396203fc38706020fdc03f4f3b915a36c46de4d3f8a6a34fa683cd071e7633c271ecc150696325472b8e3c9fdf014c26883609fdb1f6c2c8492594d20b4c6f7803712493fae18c8ccc891b2fac24640f981f20e6a7f4c535069a0aea6fec053089e2aa2097c131012204ba35ccdfd0d7124965348cf916ce08dc4924fe7828205341fa4fe5993e2cda7f1cd1d1fc3087c6874e3d843e085c6878e3c9fbf0d3454e4d3b811209747518d3a9fbb24d4696440b881628227edc7ab0e793f661958a729faf33c46834d5787160e1c6ab47a786ae1e9a7eac3b91ab2360a46ac6ef11a906161c1836a830706140c14fbd992e29ac5348c831f793f4e38584fa9fa314847e7c08907813f364048e348b171484673858b16a93f2e2298a7e9c23271c7084c0982d2302459c896a9d873b0c53a4fa59b6a14e427d4d939b262f8c4b78e8f9a72249a485c3191d1d182618285e90c111e9e40e8fa48f3327143cc890b142a1e9a7e4ca731b6204644584fc794ea1c4c6964fc594ea1c5432a4fc391e22cc44774fc190123efe4e387088deb1ad437a42af855e29d2653c4df194d14c614085309f7b2ac42644f239e4629b25a1c9cf16853eee2a88684974329ac0fa8ba09f7317646854fb794ea251c7c94fa59c6a29c27cfc81b076d3da61478f69051e0a240ee4f6983ba0a2c1834f6594de1abc2f04e85810a34826fecb1d0da1379e4048d82981f229c4548a6f13fa303a6c2c5271b092d7674b8b5c940f224c5034d2788662b5268dc73904de1a82647c48f1d152fbe53a893518ed2df60cb85e91f4925265f78a72911725244454b4390122cca54cca6b03d62a640f64b338d5e1c22505c949103226ea1ddc6f30775235655c8de703fd1dbe10f8b428c1f229c4548551080a323a157c93d055d182661a86588adf2e44505452f8112197224cc535070e2bd21a1c3870f350abe50d8b32854f011c1cd42a186be2a5a0f3c9d51ed1077626384cf14fd03fe07f8569017a06b41748b7c839b3d941e2412d94da1a3c685871d0e7103fe07f8a750eea02f43b787770c82190c31d84f905923acc09680ff1d66190453a864309f2286c1cf821114d904b66988c8b14da154451a81e71a16352c4b082c914ea02246988c8b14da23542a888e5146a079c3478d0b152a1ce44b18f9f04ae09ac76c40ff94ea1dd405e87770542155c2b182a7055e1904321863b09f203fc2608499093e2a5c6a5812d0eea190453a864309f218ec05e877703020734633856e839b06046a58a7509f202243f181cd0aa20c447cf83011a4e098419384fb172a02a430741cd94ea13e44aa85751ef214bc0e68e84825b3edc1c5855100fe0c4418083271f7237f207fc7750c8229d4321863b055e0a9c2b18557054202f43bb812d01fe190453a864303020774304855083bb29d427c8c7681ff190432184f90eea02f43bb81ad0fc607745ce8bed12aa0c4c07f8a72825b29d427c85630aae3edc2a88d4b1f7229b44ad8d1b0a5e026c13f860d1b6a339c0968ce1197229fc0a78147068537f6536809b04f515be5ce8c7683bb06047cf856f1ef2076429181dd03ee37f27dcca3503ce1a3c7cf8d8e9f6f29d427c85750f4636d468d4fb58a4213b427d4d1394e6115419b8d129f6725e47454ecf94e223fc7674fb1997e137c52b467f8cfe0c227d7c3831a6d09ce13982709f5b29bc1628a890a913eae2d78e1c9f53159c7d3c3571f411df617982e90ef93e9635689ec9abb024c6ae479594de1e545628b769d6b29d475a86569f4729a44fe87ae96fb0b0c5be4fa1871e3d3a7b8c4e71ee20c1a7cfc1c9037e05a453e4f058aa229d25a7c5291e092b1e10882c5169d28f62e78a8f14d9112e2258ca907ba2e046418c81158e32aa2a2ca6d147a1512220c03b088126de4db8a6a9ce306847384f5980223d627a1c19b1e8533864498d24824f33840934f9d9ea229ba77dc1c51df53e6e5198f0c94af295c5354659926e19627ccc78b041d10ee21d8a728c07180c5354edb9db629ba28dc51b14e938667708a6e85bb10cc16e4b7b9d7229d2445c88b1c312cce53a84fb16661e6a3bec77d14dd0e561ca8b7a9f2f02d403c4f95810a02ca784c4591e1131266248a6e94ef0d6453b4ed98e9e3b62661c35b198530de4538c369f2731ec53a4f91803a00640ff4f8f8046007c0ff440b94d6109c20d82ed0136048c2054a3993b628e27c6c521143602243cb4f8b87f63e26649814107e50dae2938aa6805b0dac0168360924f249c5344f87926a31ea750cea114e93bf653786af1df93d8626f89b89a8325744b5402b83d600ac6a0436994e60da454c836a9e6f3b8c53a4f1794ea39546f4406d8a3e085c04483c1078a2e440a6806c9bf73a9c76e8dfa8b7329bc2b685b895ab130c56a4ef9927a2a52650c3330b4d2d7673b8ca08cff19fc5ae4ca19cfe)) (q (ReplayFast.packedGroup 6 0x159c47640af818202ba548ca6f01722a42827c737130a1f2a68acd1514e1046608c8a72a09b29ac05e870b14da409c539504b91aa372a824ccc91b6236e2024c44f009107060e080449f73206c7dc8c7ca0831cdc58c8732854f04cc153436589be078c1b245f9903a17e2151c21905e60a8a345c68b196a23a664b848c881b10342b6856711d229cc22482f314d629cc25d84af208202ec0298e8891d329bc3578947204629b438588e91735411e29383c4881b273c4a3840d101226ea557ce8309d3351c27485a18b9e40b2206c42509be16843578a6f155e1032822ca6b00a60ba40f15043966e2d047f74d2f8892007419581848fc723ec47c45a1928e33c2206c7e314e611245358d2f0b4232ec20682e901220cc41b281b103c50af60d082bca083050c535503f89be13444dc503d94e61d14689503b94d6326c5eb500b94d60ba4805501b870e14d472a901a8a1f29d429a850ea0732424627503781720b020d7c1af06f218321bacd1d201106be0d783748c8f29cc3a28647060140d62468dca887b014c21e503394d640c60f5850702ee011c293502f8ace102a7f4ca75070e3fa428e87d4a05b338c6e5502b94e216fc48386d0a05329bc0aa870b0ef140966768d029fdf3fbc65a901f992e3aba6aecffd1c9235746404e2f90fe38ba72fcb57200622046228e5e9bab329c1cb4cc99baa332279dcdd5199522ce6ea88b290a7214c79d501390a636fa408c8111e7540464088dbe88db341423644e99a0a13a266dc44b19b5403e1ee8cdaa0070f7466e4b5787ba037a419cb5710653ffe5ab883a9ffb2d5c66c468b97d61a2a7facbeb10c53fbe1a5868a9fbb2a9c7fe43bb877629ba7e8c1b3203d3eee44f8ffe9f4b0d5c8074f87a02229ba2bec57d14d5165e2cb8a6e9f033e1c53a46b98d7229c27bfc01f1fe93d0e7ee8a7488170e0c20545318a6229b277bcef714e93c6e50c8fd09e1318ec7aa4efb944e274a693c2d91a4d2df60cd8b7c940f281c53a4eeb8e1e3d0a2eac5d514e136ee8098a6a969f150453a488b900e222a32cc805113a1962552cd0f192e112c5368ce3169e2fac6dd837b1549399e4048fba9c5f22047174e5f9a3a36ea717cff71b7533c64e78cf0954b2a9468e4cf1901226d2653c34b10c531165368ce30d8a3f5a33cc6f3037e1aa433c8f42954b33746788aa4986f139c0874bf58896333c06f8cdb11012d3e6718a6d01be220c44086c5199e336a55dc9351f492a36483863b1f851b8e3718a6889fb113c27e49ab881a137c53581e51576329a4c2ca6b05e6060477548c58c822fb463e8be091333fbc53948798112147c3cbc2230f2d17e65468a7081db139c0768f1a89fb014c733442393be108a1f1cf7905a6059c18384e72005056e2998cb882ab056c0aa86410772379c5384155928e40a40e48a6b0bf21abc534838702aa2e745ef84fd011210cc4958cea82ab17e43578a6914d605540fb84fc82ab40a43858899070e17e43578a69197e29ac1f189ab0ed6137c53980530356409405e898510f21f6c77d8155186d13f605e8a6b14e6115481285f90ed640a4385805307c61abc5348cbf09be177c5eb81810d4202746308899070e06ac0e489851c6204cc080808905a629c47c08bd909fa23124c2d0290392251c2908b9d17bd21e654e902f1256141a0aac4df14e6014c22a8339130a0d8c43c8ffd0d42055404e88c502460b8c5a745f982b6251c2ff8a7087c707140e48c7d038a056c4a389b31cbe29c20add029017a056c5f6868f062210240448c890a3e190432184f90e164094539874514d638c4813805309a22fd47fd83011efe3ba40218a69060e3c9c8168f4905b61d8412b82910e71056e204902b017a0224644851f0c82190c27c863b14e20e1c814870b204a0c4c45388050bf229c4320864309f229cc40288a71912147c1c38909085e23dc535805309a23c2405e9025205240ac3208643081229cc53584d100a60c4c6448ee91c6210cc21888a70112147c1c3870b09fa14a42998e2f02b604cc07b8f6b1f01056e53984d100a6409c6228d29013a0f8c17986a115c606040ad8bd69e1340c477f8f09137d40c603a851708ee1d147848b828bf317e43e88e8507f61f1c19c8a6b14e63ba402984d115c60d843a28eff203e0c1c273803d020d3e062b78b911f0140be17182f11fbd40b602681bb001e003422a87451c621abc4a48e81022629ea815cbf12051102e217840aa05329cc05e8a6d14d6409e029843ea04b28d4536902394d640867158a72950f319c33e897d12d9081e535820714d60bb4543501f82c205c423b86a68b3f0a7c154859e9df707242b08efa984b008400f84e718492e8e1c38ba29f5737ac46fc8df1f55407653780b915a535765588a6a979f0a0c1ff8d5c806700cc5e7501b8a3e150403a901988d6145a80bcd67202b3e443778e408aab29bc3578c56885b149416a842d0aa915f6029857ca0270694011801f003613347bb4c5794de18ec62b462985a618a2808c56d1945403e2b68b989f4729a40d5819713aa16dc7d149c193b627044de500d8a4e0c1c7ec83f48e9b1d341438a6ca01729ac0298bcca0133cec6cc8810a00f2d1c6f94b459d2e2d125aece8b11922d727acc21d043618941808745006a3d621b8c371035d15d62a88574a00b04cc801c037021d) (ReplayFast.packedGroup 6 0x3a041748a6901723acc118823314e6115409687451291044e02e812b0ad229d40898616825f1ab4616412d88aa014c097405d80ba408207cc6b70d6a2b2a02ec05d0dfe03e45368c0b06c904467ca830681f304ac02e8a6d022624d450d8a3514d203e437f839f1aae0b7408840f994da01745388935025a19e40f387d117da03e2096ca730c023a2c73b89810b5e37fc6f58d0f182a329c6418fef2006311468e8d9914d22ac402e887b0dfe23a47248eb72092382c7108da314da286c7368935192e338c3b289b718023b446fb83af0be6134c74b8ea90d8a2d5c4418d1f1022169445a88bf11920d0c09581a509a241f402984551c4e316473f8e931d4e20b42e084610dbe2444487812d11c20eec6d888652116213a4dbca6d00ba286c49a839f02aa39b445388a90f1a3e724c0ca6d17e2017243dca6d02560174089c0751d0104465398535099a1e3c689819510f613340d9817b207502366008f4a80bb4084539808d00ba29b4538812b00a611542688ffb02221e2c3418fa30e0e29d41c386f30d5e20247048b8d0f0202f401d82f30a3e10f40898097181e31d477484b518d912ee8258d66811b29cc22a812b14da044425d808c80bb04ac088878b14e229b4379898114ea29cc1c380531c121abc4048e03017a01748408a4e930329b4088812b034a29cc22a808c8777141c6f28aa8811b29cc02984d10de61e2c70486af097202f404683ba822329d41c38111130229d409589ab88d614d41f4498194e629d408883870a6a29a40ca892b14ea04ac1c3811112f711ac29a8a69034a128c73087b88f1f115c79942dd89860b72088c1110c2f29b4810411194e61e3c0888e2719062e0460a8fef200604ac53481a51562343c6ff84d100a638ac6718e5f188a34743008e7714ea0e1c2d78deb182a3fbc3b28edf1a1e36644088c970b4a3abc45a8e490c2e317c6d190491c16388463784d316ba31641d78df71da2164e6008d911606022417981e3136d04465398a7102221f643208643139628a447f86f31c56202437a8a5d1c8a3b9452c8975130225ec4d58e10822329c447f86f30f1e1e1453890850fb228a472d880912661bd44e38d55112a224408887c120b60bbc4ef8592936f2e84074904693571dac68d478f82561df653a844d0176159c1cc8a6905422bb41ae84b51e2d185e8308eb6825704ac5a18a708bff2ae43778d22825729c44048a690256069c7e0412b825629cc3be8a75070e115453484bd125614e404d865305da2fec4db84df1c69108e49f85fe82571df453a838714e604ac05c845500a60ba45cf8a6d0de629a4538893305d2068422a8053101238d47e08b1f13561db42838181124624ac7ee412b990630547f78d0f084629a45588a711b32185c6008d5f1c923adc2d78dff1bd6320c5c08c151fde400c6228d1d2092382c7108e5f2012169445a8e77117e271c3be8a7510121d946d88a7308aa014c6718a6d14d22ac476f8eb10dea38d438484df0d6e069c64b8ed1168e0ebc2f984d316b231643ef8e2710ca02ec5a2884f0256126478c8f768c2f36645388c83170230547f78d0f1cbe400c6228d1d2012108c6f585a51bfe16bc45a8db114da29a45588c971d5e392475b8da3209236e47058e211cee22fc37a89330de629cc22a80530efa29d47588dff1c32418c6c88b1f0d6e0bcc582850703c62d140fc85f306763b341d7442394e6014c5348933145229c472287d9138e29b437a86f30f1e202447f8fc11f9a2c7c2118a5d0d6e069c4ba897314b20ecc75d861720813f5602385ca97f7024c1ff8bfa8efb29cc3be8e2a960b014c26c8c3b20d51df65368a1b0dea39b445488a71faa29c21a1c38b068504b65368a35114e22a41dc89470dfe0bcc174877d20522e740968b04a117008c0108118a0ef08ec1248d149e33006400d8118855f29d437f82ae9d0329d451a90649a47348c0ff43658e0e41da089c6af1c06017622a84d11ff608647188e8114f601740898ee9082e3c641b2508990121abc70490878c8241c2842c9051df527168018d071fc521161c3852717f51e3e3c789c5108937f604e8dfc9843188c23b80b500fa30825b5c26904ce2daa827c8ed20ae30d239eca6d1476187439e904ea10311dc23a9080981f1f746079083870e293a840cf671e6941fe53686f30c361d048204f279e4e415277ecc0b1df941f61ab8f4ea0f7154447744239376108c3e04fdd86563f726eccdd91be5410e64f9042a0f329b451d8a42a0ef154450d8e6c83df07bc1834b459d1639dc300810109a6232476f8b4489fb1ca427e8300a0eb373c79d5073817a02e43e15071938e193c4da506f90122a324e1c6af13853b067608b4ca093368c824506d9c923a0a1b4ccd72049051e0a383688bf30d5c2fc506b8b9607d469f5049a0264122607c5511cd903e650d8c0f1cd903a607480f8a0d318d482a506794ea14d423587d4a0cb29d449a8ef69eab11647aa5063834e068470c4c679272319a830c2171a55417e0a0814d15d54176484842f11ed416e6ac8d9e9c6729b467285cf1c652d365a68cc8a0b3333c55748df91be31625c3c089170d415e35a89b4a023368c8085055860a30d43f5846695d70fb457583f2a0a70c141dc8d0a9a530ba469450519b4a212a6facdf31bea213c6f588ff1b35350e1c48d428183))) (q (q (ReplayFast.packedGroup 6 0x1a965358c970d491fe673188d30a12119427581b183621fe2352cab10d4913c638c864b09de2d6439e4461870e419a17fc50918de118438c8b5909d50be617c82ff09e11e9e7fa87a714d52e365358ca720851fe675587f896fb3aac41644ef9d5213ba5accea90ff12d366d290128a133ac428445d99d62176245bced3116d22ce45988b6945b392435146f785b60b143e14469945a11a2078c6f701e110b6626842c86e324f41b84a5d94ba29ba4edc9db14d128b61038d5c81d7081c64b8ddb1aba29ac7418b4101d50d8e1b18a6a91fb29d45088a2d0f3d13c627888fd11f1081e1038a6a968f24f46f389c71012241c40686b520f52cee5358c9716752d166ff85af14f111a682c8ab108d12cee55890348aeb29d42ba87a2967329d458ac93d0f4515d659c879c890b15d453a438987121212582cab114d1245e4a0905686c7068448b418d83922244621418780a60e1c29a833715ea35240ca8f7706c6248c1fe90331c6e0634171818702ad203635b880d13692ae62d78df89557392c1e28f0707811d363a68aaa956f29ac0fa804b03d117fe5b385fe886f32045348d9914e210dc4278f8f15723b2a4f2c01913c92abe6678c8119c63ffc5368a69202e1a92089c67b02252a9649e8a710b7e241c67888090baa178c20249e594da00844f28ab71c1d2a1e53682e504222832089c6ab022528f65388809139e40aa4edc2c30342076a4e1c9db138511a66678c810d16335c53480eb08d228f252fc051151128f66a38b67199e2abc6a385ff947a17fa45ec9cf117a33c252ec79314b31abc6244a4f843208447b245a19d5a2d348458f191bde351a236cd030b4211b251ccb1b14d92706300864a936f0cc431249819d5239fc74989498c9637ea48bc1f505d23f52485c08507fe0f1a02ec61700ba29d4466c93d14360e7a462c93d1e9922f6355860e91731134718487b982a1d9407548598b161192371c7191d621b8a26ec4dd10b104b6174812c90b30bac6bf4857869a2bec1e3483381720afa3d3c7a70d151fe675888568a9b06dc0dc8708836339dc556405d80ba29bc77381b08a5731f444241b180ba29bc17480b914e614ac02e8a6f01720ba421e809708aa014c49985fd14d227240dc8d870362137c198836114e220742a6452b858a14aa024c0bb00911f8e1798a988f4f2d047f2473d89d61192103cfef1682081a371c5091d52118442b84ea8c97134c466464996ae220a31bc87f110518ce5ab88808c0721fc44045d99dba21622c5cedd1bb9142676f885889df3b7c43044eb9dbe3772261c08b0f1110ee6a88304885b176482943719b6a13ac2c541af86e206ba205cd4f14dd0eee0118d2e825f18dc0974395a0c229d20e0c35b038109ce1398a6c857b0af4537436584463f42075c0eb10650abe261842c824f190c5be4113837e3baa075c68b1ff9017656b8a730226049c49980eb00ba29c44e39057136a1adc157865920aa30d48348d5314be29b41768dfc855f192432585d50c65081e6ea8b368227408456b8a7314e2049c499805d01d6081c02982af089e02ec2178a6d0dea28ec4e38e35136a137c0d386b7084a41547a0861d1ee6044a157c2af071e10bc53686f50de624cc21487a714e228e426f89df1f82196484286b717da0ee461a873d122e1f8a19dc5a5116d081e09381f994d2079e35781bd9f8229c2093c0eb024e01740954127824e102c075412781d60174093812b8ace0aba093ca6d01d6017453980f586ae3e845b140eba04229cc07a8a7100ba014c0758809138e29b437990851f9a3f0432c893309be276c4ef86b719fe0ee439e8917209d03ae539805314da1bcc02e8b6301ea29c40d284d1198618047b18659147641fc0958d15101241bc37a8bed1f8623fc484812701722c5c82280eb1ee211d41aa83931215049e6008ff51562325c64f8b37200631146f58db10eca29b43798ce31c4e343c5528efd1a3a22c460a8c830b4a3b440938b471d8237d47068ac3117231bc45e8d991dbe36c44278fab18b21fe45ae8cc300a610ec23584b90a6a3654287412b834a29b419d907903f20bcc2be40f594d229c45a18a690f1606f453886831f46017432c8d5305da1abc83986e314e613445c6803b055e0e54029872501ea188c3a286030602138c485812b186a2fb40f38720837b29a43c5868314e21abc5c688091f46421402e8a6d0de629cc029820709a224cc37a865914763c9c4e08c3517da187439081bd0f06245c7ed9040840f1e2c35786f320e620248389089114219046198bf301160b1426a41e788b23d12095c0530c0641cc2688c670302081c0478306822707a4283818105e62c5207ac05303760d6c79e40f18c8630d446240eb8ad23b1a03fc35306b213f202eca7303ce01fc50d8113129a017409580eb14da0e7c1b2850906163082075c0b9204d033e23a84771ce229a203fca750776044c0958a7119de017423a847705d201fc0068d3314e611dc23a807f009a0e1c3128af3036e13441ad8f3d01e203d407980eb019e13bc82281cc877701740958a69022608c653a847508ee2bcc73841138462079c33c83bb14da044c2bc4679a0ca2fbc45488a713fa24d450d86ff13922cec54389731e490eee11889351436017409582339dce0e7a118c1131d8601720f3d02114da04ac02e81b70226) (ReplayFast.packedGroup 6 0x17d67c88f8f0a4e242447d8905139a0dc42fa8cbd0cc7284453a437386a20dcc368457b829e3e445588a69133a24cc4e482c51f1e32ac37786af069e1aec331896d0a4202245d18ccd171629d41c5857b1aa11bbe06481bc8d9f04c468a46258d5e0d3c19c45c7913e29d22c6c7c105a22bbc4b5894d13e228922c3ca750e1625846ab8cea88f3258453643718a3e0e1c1e24339858a20ca064c89901920bae4498a751dcd032644c838b067206dc0648a75144a087c28f847508ee195c02e82038a3e087c5588a690dde32ac654820318a63e3c7c882c50cee1894751816b195e32340b2816d14da0bac14d8ed915f63a1414c40c991320e2c19c81b7156229a46558ca90406314c7c78f91114e22a42028527058a022453889cf101224f470884df08f2161c6fa889914e224f44548ab114d2229c2028e1109be0ce41c58809058a3e447c78527036e32ac654820318a6242421985c719e22a7417580c903360c445398d7f06aa0d6c1b88cac819329c44048ab114d2273c45488a7080a15440648b0713da16dc2b988d500aa1b4422c8fd906e62b8a2c3cdf5113229c449e88a9156229a445384051c220ce41c58809139e0b140db8cab1952080c6298587121210cc2e38cf105d61634175893d1c22137c0898f2314e516362a880c9160e27b42b98f2d00aa11646504587927a0e2c5388809156229a44e780891f223e3c29388a9114e10146558c9319d61f6c4b38d550d9e19ec2c687a50aa2032446a83731f3e050402a858688f3324c1e28ceb0fb6148c292847917c61b3c33d858d0aa2032446a89ed00aa3bbc53986cb88863f2a2e3c93d156229a453889cf1152229c2028cab0fb61eb423186cb0d9e15444b589f312ee171a6facfa514e5226619c81b719160ce444c894d1d8624f444c4c8b9c4629b244cc0b906721e7e7738a75146a1e8c5cd8b5e881329d43cf879b0432279219cc40914e612e444c856914ea2ac453483391bea24f419b832b03fe2354645899913ca262c6fbc181201527966da8a3513c937d62b48a750ac6155c5588a69195632a41018c531f1e3e441c5889306560224678852711aa1f6c4a38d6113322724675896b12121b2c2c844bb999e12ea6f2c6190f712db61e28ab500d22db26eec70b15b111b6667846c8977391c25d9006850f0a1c3a68a6c83f33764535876f08f607e26eccee714d525864b08a74958329d47c68f8092c328d47e9470f94ea1c2c51a88930ae9183e1f08a6f01720f84537805d01120b144b08b910a4224f4535865d146a2b04387879f1bb2068453489c90c1d37661f08a6f12c229ac16282be92c30f84537805d127a29ac16280890cba28d46ec85ff118a25841748a989bb30864560c52109f5258649e81a114d2044c4e4860f0af5231605480a504ad0f8653581e58e1628d402e8dd903ca137c4a388c51d4213ec45388a9077239647b089611f710796385805d1bb2379435781e50dee05541f041e580a601746ec8de5146a1c2c77c80890bfe23945eb81e515820bcc4a38ddc918b251c0aa862b93522b5c4d989bb162634e453481a70c550f8635786410c860f8451a88c49bbb1abc3858a350ef240a446248e5814a3772462cea111ca23126f2ca350e1601746ec808914d20b4c0b38ddd03e22f5c53888091b0d377602e80a90dca095a6ecc4d100a60224242851f1b2205545824d918a3e02242688c2114d1121624280890e1628d43728d90960b1c2c5824d9189a2014c6108a69160b2d8435e81e3069e1bda242c08909a21c2c51a86410c861b942428b051843008c00f801b05a6059c0d28ba904ad2c163838a6893530b4c4d486f68dcb24d454a45ff8156364202bc03d00ae244a26ec4dd03161b92236c5ff160a11b25a3ccdb171a33cc68e8d11187e29a46418ab11841132664b8b8d199e3abc26484e91802344431d8b46822f403c6798fd7022e3f921b4c3691ab51766011801f03f63b5a0d8ce6311a617640d884649bab00dc0fa89da9b2b10bc5c54b09961241740824d918162095a693c5571a4d17fe6678d030bfe11b2610ceaf184103e649e80f88c93192431986c5199e403a6c3ccbf1b0535761c3851f208d354656b8adf92122b7c15f4d4f885e2e1a0fec20503f913be38c84ee96fb3b046d8473d8c82190c5f6864f0fa22e9a277c4ef155a2df439e4a799e7229e202ec05d14d506c62c581b09a5f0e347a7464b9d5a22cc7238ab90c9534a653a851f043e3ad2691cd991886359c81a4d1b9bfe16bc71c4d15817234a2678c0891fbe148c42b41fd83fa0c1a636c2c3035a40da25dd08b20ee14c425d49819d16398c73b8601130130ce6a3901509d12aee0d08c328ff316bc6ff8abd1d821fe2274d06d09d114c68458f191bdd14ae4e4893316663f147e388190a5509ce53681750a6209cc10c8aba98cf339453685cf0c91216673b833b10b129e653c864a8ff32d1472387f88dc73a2c371485998be2162325cc5f18de192a278ce770c0213c23fccc6f1c0e205c62d87f8988741446ec485994f231bc371464b8e32192c2ec8b5910b11b8e73b86010dc50bfe7238c2d15720bfa607d0751c8e30b455c8c0e916716bc459440b94de1abc2054c3383723d345344b7d9d4e2df2616c5af06753086836846c85ff317c17f46e391921b8a17fc8c905fd303e62f8c6f09e1)) (q (ReplayFast.packedGroup 6 0x338453a451b80ea146a577c07516f52b8e7398a749577363c53a4aa799d629d2552cd0914e92a8603a8cc4950f29f453a4a6380ea31d252fcb9d14e929665ec8a7493f32b8453a49f396c229d24f8c0751259160603a858093b701d41f445718ae229d24dbc8a714e925ce4548a74921727cc53a48d593f229d2388c71114e9226e49e8a749133285453a483380ea14323f8c95114e91e5e7fa8221201e017466746ef94ea1c5444d8f368d971b2c38987151eda31f461f46cb80ea281a32ec9731b2517ee534892313b5055617285fa821f2aec19c407582aa1974534810f1126017403a80890a3e05a433d867714de08e461f8a6d1036206473a8cd50aee38220aac10f143224f40aa465d821e24f450c805d0d9629bc33b865c8d970174087893d1432224c11c8a6d1d3619760b481559d0e29c2087c65d00ba01d428f8387011205541b98b87127a29cc36582d30f2e29c44048cc11b06271c4068a6b09be1ad402985510886139c22a810f006a00dc1838f1d01ce3c42087c69f021e02ec733444381120f842218a6c8d97197403a8a69187e2b5a35fcb911da9197602e80750a3e0e1c044815506e60f145c38a6f03f2087c162865d017201a45b683e3154a29a20aac075085e29c453588091b061afc03a8a711012360c48486b50d6e055483d46bf94de17f410f862514d1199660b8c368b7300d40ed437386e60f120f2cbf3189d01d65358a7300a613448118a6d00ea11542dc8665203a32241bb8ee90a3e07940228a730cca29ac03a901d0a3e408c5368ee700a6134411181550d772d842c78f9914b1011660b83010e8a38c402283071de22e8a332c05d14d216e4539862d991221e479a45b994d629cc268845500a63fea2c3cc4f1bdd15965c883870ade417c183454794e2242482e8bb311e515165c88b6c8a7b11647f844dd8432085c7a144bb8aee29d2229cabd097508766358a74811f023c229821b871629bc0d68f8704360874490856d085e2822229c08f056f29bc0d681f914ea16e45368a350ada031c15b8b1488870b4c0b38c2912aa337a047ca6b011e29d42b3838300ba0d66217887919122484504408f811e0e0c1ac82d3011229b421780bb089a40bc04d900507e610467cd86651f150fce536809b05da0174139c2d3011218347ca830702ce09cc290825686b307bc3858a35070602ec45c8ef900ba0d4e1698089085e02ec80282af034a36541e2814d07fa0fe42938167015e23142ec825703ba2ea2170c2d3034a18b475f41ef912608e2047c08f14da2d8c0a1cfa914e5023e53984d1009202ec0a1805305da023c0f742b994ea24f45cd4293858a312a11cca19146a3772055c0ab014a07a20d7c0b9054d00ae44f802a80ef3754534402b94e606bc0a38077150e28d4162808904322394011801f09a206dc02e82390a42095c174802a847306bc03b8a87146a086402e8677127a13ea0d7c077150e29cc1f08147031306dc19c407780ba022416282e100ee01740a381b70cee0b14539838b035e224c5348dd50a4e349c53984d1036e02241c5821b043a08e47ac8745078a0cc47f5818908620a3c145806305263eea0d7cd8f126a0ae456381ae85c3098412b8219042229b451a8ef8857324d4162805d011209642918d8f14d237542938d27036e19dc183832b05c20ae455381af94da06ba170ca69036e0b846c084a318d90ae653484430527114c0ebccb91bc906260448a730a4e0c1c1e18feb14be3c2a03bc0771036362c53982c50112051c49e9021031229b418581b700ba19dc16283551512363c0d7c961067106260d78a710b6e06243678ace835f29cc268805315b5062651e86d10f4a24243ed8c271b0901de6c5805d14e60b144548147127a229c20284d10cee1544188867b03ae148429286bb1e3e25b453687db04222b1c03b8aa10e8a06240d78adb0096149c183899d1805075e04482c500ba096410c8d171bed062629e84dc828f24f456b8d8b1152229c02e889314e60e2c4da89bb15f210141dc8c9707be051c5638a6d146a0ce41ff8a6915f20224162805d0432086c54a8e8504ae0f0c484843308620a2c14980631ca61f6c72689db03ee32e43658a6303120fcc4db82b8828f051c45488a70772344402e8ccf19b638bc6798d1d201210145348dd51c4e224c33b85af1bfe36c45398deb07160ce410c821114da338c51a860f14c22a541838ccd1fd636643ed814f1cee2a246ad8e9f061616843368a79052e075a190c60f150d075e7d9896a828f29cc7d280c711ce362c1908a731f4a239c6c58709028e1acc3558550828f29cc7d288e71b161c240eb8a691baa051a190c7091732229c454835306b22a24680414794e6112421788a7115210941dc82bd14da183c18385270656051c5dc41d791261124063838b085e017433b8089058a008456383ff082234dc4858a6d0a4228d449e84fb0b0e08640eb8aa10d7e15940318e5307e61514198854706420c7235fc08304c201c403187f08d7728d42b884fa8193032453545f599d6053478d457b843e29d410c8211127615d212ec52304ba05f41e24373829a2e1a064cab114d20dcc46a80c9126627246558a711f821aec21c437381922ac45348b490af62b5c4998a73065627247c78f9119563d3458986bf0d76277c5388ecf0112149c2fa8fed06e5) (ReplayFast.packedGroup 6 0x13c46888c6f0e66186c5a2404b991a017466789330a3e022426f8a6b05a62e4456b8d8d07be33cc73b8f7902d23a8c6508db114e616bc43c8deb062a006478c8037009607d45d68a711b323f044e3843911563ec465f82871f92338c5d08ab719f6298406b8d031ab63ab445b8183121210bc7e18e27168a317c63784f11d1616245f141838a3e2e441c38b8904ba1f6c14c896b053a25e40c1412f917e142203fc185025e29c4539804900ba30247e086af0d6a1adc5358a69076621e472d8a7709fa01fc1928cba830b29cc53884df14d613447e6412f8092008c53980bf0112147c1c38372817f10bc4848a7110123f0c29e88f0809301245398a6b017e2c0c77940bf8442023c53486cb085e3ebc05f4049809208845398a7118ca20245a18b9910fa29a435a86b714d63c1402e8b9b14da02247d8842f08860eec1c182a280930124632822114e6171c02e86551f6e2e6c10c852114da04bc1698a6b14ee30c40448b07071a10bc55582fb184e012c538841f084e2c7c2e9412f98ca171c5cd8a6d1f8a1fc41108a7314d217e42958a71081a182418587251a5d01261108a73025e171c02e86551f6e08640c2812f16c629b4110804914e506160c2842f0a422d8c5368c310b8e02245608a6b155629dc1c641858b8e3f143f88c7d05f22d8c5368c6511fa3edc3cc8a7314d21abc3c989c90a563c944e18a6b13be0bb4540818505561bb420581b70af906163d985b312c610ea097cc65044229cc535828314d21abc2fc89c9207e0ab4097804b05e904be110828314d227243c986af14e629ac044842f0706112463282f712e626dc47388851f4a38242058a5d043212ec48582f314da383c0978a0d030a0f4c5b583070e323584199867e85ef2e6c1518a6d02ea0a0452782ed12b50bd656d837d14790ab62178383077617d423c4283811e29cc535805d011210bc1c18c6505061ad435b8f0508862e6c53683bb05463ec45718a708547149c1838aa708110a0e04781bc844329ac02bca7100ae009453486af173105262ff830680af015c0128a69017f0174539808909a21abc715805308aa27cc5368ffb1552312c2a58293012e31ac77480bf01421d1205fca7309a2014c22a8ffb1552025c77485a68143105c2c780a104b1015e538802514d2273c4048a7306ee1abc1ff902114da312c2a5829318d6015c1c58c13153a3d5c3ed845908c61eb46348f0500760c4453984d100a63fec6124057a0421982012ca7314d60da45358a731c5600944db897307720e2c5388aa5101229ac5368c4b18d6226c4e38b991c222584331889900ae0ccc74283ff12123d5c54e82f70fb61f0413582f505de2a043d487830ef20ab4015873902d22ea414f858d0611015e5358025136e25cc1dc8a7114da2e640d2889b14e62c7c1f0838b05a605240b4816300ae29ac538802514da29cc44d8b1f189631ac1c5808915f2331c2b9845900a63bba02bc30700960884543830b050602e402b8097017d0a0e539877905e62e8202bca730e8a0c0456d8ffb1eaa015a110c181156d052644d8961189631ac53983e1136e25cc1dc82d315760a8c5d0805308aa0c1c7778af8804b29ac5388aa510121c845f984590442009402e82d30432152c53682831136279469d40258cc2017463383330042006453888090d0a02241698a731efe337c1098215113615d458f89c71b6a13745fd8bcf17160e146a181490fb60c74734805113d6177c5d4831f004a07dc4ae83810ba6221c1bf4661857229b2110ca710e421164552880917e629ac6cc8e27044229ac32a866084430884330ca7306d3152c77942218b5e37fc7fa805d199e403c31980891bd620246d88a7318ce2e2c3ed82b914da1e5c66f88ab1cee05a40b381631f92226c2ba8b1f138e25ac08c89a712fe08847ad83070cc23bbc0288d42844318047458a6d0b9e33946678c2914f232341ef8ead04420da21f1cd8d021d02d61128f97016a020428f837307c51fce217808906e115165308c3285fb088c53142fb8a8a0f0217cc2fb05fa0be205fc0bf002a1fca297c2c500ba14ba17fccc900ea0bfa21bc43714e52b7e56f8a6e8c97192c03a8c0e821f043c5374547885e151a33fc67f14e932b61708a688cdb312c336415582aa29ba2fac0890bea29d2635c51f18d52bde28f86e514e924e649c8af688d311a4535418d838a0632633c51f19a629d238cc38b0e310ce619c8a6e8c1f183c53a4c6380ea34a23f8c7f11f8d2d6602e8c62958f0e1c03a8a1c88db017423648af80ba2b1a31ec05d0c7919de02e86768c93192463347198fb622bc649437599e638bc1ba45098e3213ae464850916b213ac2324ca1992e01745fa4c8d992e01742c5cccf19b513ae2c5807509d51b2e3658a748887110c53a49e593ca29d2472c8e514e900ae0158a74828f051c53a43e187c229d2264c4c914e931b603a84ee968f2d1c53a43f387e629d2635cef914e90c861908a74989728d453a4c3f9b0e29d207cc0f914e91b8e03a86e28ff301d43fc450980ea142261bc07508c1216603a885889e301d42784113822629d245ec8bd14e930a661f8a74981301d41ca440d881a29d2601d04d14e92f8e03a850e97733eec53a4bb380ea2d3a5d4cc0914e92e666f38a748f331e6453a4b6d9f6a29d258ac0751d692c1e7c68a7495f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc43c8a71016a38d453984df14ee2a2c7768cba80af37ac6219051157222cc637812e804b015c5378a71138e226c406802500ae29c40648a6e804b00945718b990c8233fc6018a59136e260c10e40c9885e271c04488090092245c5a98bed11b200ec2ea405781f200dc02b8527044229ca02bc28300ae10bc53880f9007602245538c930fb6226c5cc859114d60a9446b82bd1471015e5398a7101f2051c0e783df1906044401b81670a4e05a45cc82a514d6202461f8e271136271c02e8ccf01920224141805703160cc4293803b00420c647f583c70a42242465e86b9133a2b3c1a8418b9bde062c73b85af1bfe37ac5388ca11b32344468f8c8d19e634744088f3918be325c5358ae3113600ec0448283121203942c882ad0fb6338c2468b3b078613a46b3852116fa310c65e8b451a363ecc63781b083170a5c151405794e22e641528a6b101230fc02b8a890671051e5388b99054a29ac57184df101230fc44d811101f200dc02b82d301120a0c0a38521047e29ac5cc880914e60224190802b0322149c2bd818b050d08fe5448a73064200ac0c8818b16363344536829d055a02f4652414794d6044402e8f790af6051a0c8c89b064200ac2bd818b0545044653880b905a62e642e38a6b054a15ec2cb40f994e2271c02b828310122b8c61f84df01f2059c0b1819104fe0bd411f82371fd62c5c08842f594e22e64152880914d6226c08742a58eee012214eca5706d50a5e55387191a990a1e18c8c9284ff29ac4048b9911362a24180830f0772043a0c8c7d114b225d45d4418b95be1ddc5f940f994e22e6444d89c700ba015c169818b15122aec07c805d00ae062c5448f7905a62aec5388a6b10122e64571889b0fb619746358773021d03e607c81c9038a06ac3e88b9513f22b2c15286c30ee61c5c2708446831729c45358809187e2b8c44d82d305060c4c14380f90632037414b88af14da0a740ed81f703e6062c2908b1b0b8e051a0c5c01900ba0b4c04482571ef20a3c03880630af60f145dc85c715f606441f740f994e20a1c5358809187e2e64571805d05a60a0c17b829705f229c44048ae3173230fc143828305a629ac17b8297003a226c02e80890a42148c29282f514da0844130827f05fe0c7c6da8a7114d6226c16980890506171c46a88bd201a03e40ed8b5b03ee062c42b431f92aa1dcc05c82ac85ff0bd45368a71101230fc5cc8c6b0ee62dda17ccf7915f215ea17ac52114e229ac404889b1896258417a42f79136017404488af14da312c17b83b905f20bd663582f485f3019c12b42f7837e065c336429d9896202444d8885117a1c443d1429789be2c5c183428794d62e6444d801f004618f42fd8a6d117a1acc62585710ae9015e538828714d6013405b876500ae16bc6ff805d199e2ac46508c8d192e2b8c26f8809187e2e64713889b138e0c2c04482831bd630545c68b4719e61a7414e8b950a420bfc5c282f71e0a22f435a8297190629bc264836310a6149c1e18d990fb6412430082f885ff3234535805d199e325c60a8b8d19e6328434e80b70b5e389c6f58e8b0c0229cc6d890090c1e11546cc8e311ab604647568e7714f10be64b58e771f6629e217bcc4b11360ae42ba82f58432043a14eca6d05da194202bca6b101230fc5cc80570b8e0b4c6258b630aea29bc10c80c30b2d015e5368b7700ae1dc432a428794d629dc539428394e20e2c14182d3050e086417a8a6d05720a7415f8a6a85eb0a1c17a8c0300910bd61418a71053a0ab4535429d997e2e62143c28314e229ac1438a6d0716017444d895519be058c1c18d4310120b4c044838b006a2c24026829c855b14b4537429d88b23992143c38b18962ce2141c0b914de02f402442218c7a183c536418394e20a1c0c18cbf1f81060e40483ff03062d0c6418b8100ba333c8078ac719c6147c1418ae710120fec04485af1bd6087c1128e3d1caa343c6cc82210626276c494813f1d1636545da8a6b192e0f7c7e08e27124a045c530837519fe340c7e190491bfe21620c1caef079e0f6c1ec8182850f0fec1698089009218ec05e8a6b16f22b241f98a7307c10a0e5a18ae710120ffc1fd82d3011237ac01a82830022003414342839cee24cc30089c71c6a29cc6d88a6b191a32841ef84df00a201744958a77199e177c0ed8e2719e629b4671816902ce298421c852702323b247c18d0300921a74804804b1c7a36641108abd2022276c17f85891d150886112822105060a1e7348a6a8507088472a83db1bfe14d4745805d199e29c45a18c831702403c71e8d9907f6087c68785af1bd629ac53983df14ee24944e283751c4e0972110c3d3079e29c4404822101ce022428f8d951c4e0f6c6ff85351d1601746678a711686320c5c0900f1c7a36641fd821f1a1e16bc6f58fc114d632fc1ef8925138a0dd412ed04910b1088671a8a6b14e6137c68641859a1e0e1c28f858110662bbc58a8db51d16061457783ff079e0f6c1ec8a711012060a0c2c94d14da0b4c04483870b5e147c6f587f3153a0dc471387db0c0224245388d9900ba20245a18ccf1d463de45c883df191a05a467989c71c6a25ac21c826b14e636c41ba899b12ba25dc61582871d96035a0c1c2d30112147c02e8565009638d206bce7700ba333c5368ce314c2340c6ad8ead0c9622dc55e8c5f1a8e) (ReplayFast.packedGroup 6 0x29cc187808f1516009406b8a6b14ee24cc58f80b481af31cc37740c9a0920cea05fc3b91f8102d65398cbb191235f2047c0250c82225472d407f811e389a03acdeb1859015e6408a690d1612342a2404b85d206ba012ca6b004a29a40258ad7185229bc44d89c9136a29c402b857b0c49015e45e8a688097009453481e714e229ac537821f1266202401283e314d1009601280e700ae29c4404804b138e29ac0d089331376137c58b404b81920b4c0448057006e2eb4538880900fe012c5988a8d03c9012e53880c9004a0174044805705a600dc5d6807f08b236645358e9d008e07d46468c971a1e3c6466788091c4e37ac6ff85af16863f0471a83df197e137c6d8804b14e60dd4679866f17ae035c7f183791e720bc417187f91d16323c29a807514d629cc0c38a6880eb162403a8fe880ff2024784903911e1015e01280c900ba147c1698089199e29c44048e271bd602d45368ce51d36085c2e7862918ba39dc0b486370c02271c05f807f122e18ec321864117da300460a8d9920e22a4c32787d10f2e1d9445586af0eee29ac64b896b01d6376c7de8d0f15623ecc6818e3310a641248088056817f009402e80b514da022410b862905a621e45378a6b02aa030c05e8a7309c602fc03640b5816a0094073c5fd14d502d605a8a7281af087c687821900ba38f43578edb182a30043b28f4b08d102d607c80b501ae0094064805d10f2138c28f808914e22024293837118263f0c32189c7122e062c39e40d794e2035c01280c900ba21e405a84e30a3e03e45d18a6b138e149c4048c1308aa2a7c5a18e8b01120dc421984310fb62b1c67185af1bfe333c7138deb01ce03c408840e799062e04324900f1b320b4c384826b1c9a039c72083df02d236c47eb8a611156340c49988111ab625ac42c899b1e5503c6294815a816b03e406b80250a3e0b4c0448a71101200d405a80f1070e149c5d1837118261f6c218843317e611541588a6b00a2271c4da8a0b04d6137c7778307066604bc29485331972039c0b48d40825f29c401280c900ba00d440480b501ae03e4078887901120b4c28f830b002207241c3812f0a4e0dc422a8a6b022304f40a340f1806a009402e82d30112333c5388deb017a18ec0868c01182a36642738ff50eca081c8078cf30c6622ac21186af0eee29ac64b8fbd1906343c55889011a3a2d3462190511022412455c88b30222126407841118192389c63788170dc6009205ac1bd006a004418580f901ae0324012805d0a3e0b4c0448879199e29c44048e271bd61abc35a8cff191a32841ef8cf3070e044453580c919fe004407c80d714e220240128c63016a24247e188f108b2149c54f41119d1604bc6ff85af03060dc46cc81111156343c0c28d1d1c7a204412e412f986a3f0c5f98cc70cc903e606b802514e203e401a805d05a6147c04485ff02ce20240738b4303a234e438440f994e2009407c805d0112147c16988c50bfe21e42718fc1197e0ee467f8a9905e6009402e82d30a3e022446285ff02ce02bc0ce82911722085c10c8a71101226c41368bf303060f1207cc05d0112147c1698b9102ce17fc1898e55006a108c073ccbf0d5e076a06bc02500ba147c169808914e2202409780e70626035c2ff8b9102ce3efc72a8cbf0d5e16e206bc12f01ce0c4c012851f032204bc07381c50192009402e851f05a6022453888091c4e36d427a84f304b205a44e390711526193c3e8896b1f66149c6cc8c130baa09ac30080f912ee39044ae83331b6229cc08c8ca1191a29ac2d78deb00ba333c36389ad07be33cc4558fc91c56035a0c8c1910a0239540d1803503920324169808914e220245468c350d3e2fcc078c7d101e1068e4228ba308aa3f9c69e4191804a0e1c538802500ba1f440e2864f1012147c0448e4b0392149c1b884550322062c5d341919ca64032078c1c901e1062e61a88c120b904be53888090d6e3efa073c02500ba147c169808914e22024073812f01ca062c2ff8167138e3efc5998cbf03b5062e073890914e2202409780bd17e6009402e851f05a602245d180bf0fb604f46da84f504b205a44e389331c6a10b4135896b01f209b44bb8732827b02f4064802500ba147c4848a7110123f0c5d188f108b221e409e8c16825f0324073890914e220240978fc319fe421a097c0e7004a04bc27a821701922424626802500ba147c169808914e220244e38917060a2fb45f988f114d609b422c81470bfe02bc46283f70e1226c465f87e2825f00941c385af1bfe039c0888d0f0192242402e851f05a602246678a711012389c6f58b9104b215bc73b81690fb6271c48b893304d62fb464689bb1b1a25ac3008e41017e36c41ef8fb319c633cc53083751a3a351c79c8ec118be2d140974147804a0e1c28f8ba31fce38c4183412f8c8a13aa088c0c912123134012805d0a3e0b4c0448a711012087c297867716b202e40b489c7122e0c145f68bf31f8623c405f838b04da11642b789330fb626d44b5891d04d61db42cf82d11db20c2439b83331b6a4032073c0250112039c2978d5c81cf29ac01280b507262e1c53880e701ba1154029836112662c7a05ac02500ba0b4c0448879182e02d401a89eb03462d4c52e83711256394429340b590f2138c05a830081f3392c12c8ff30e9903265388809004a0e3c535805d1a9e)) (q (ReplayFast.packedGroup 6 0x14c22a8eff1ff60d8472a8ee907ce3cfc02740bf828600340ad870718fa050c047851f070e2ecc006815b005a29ac05f845914e613440298ffb1caa0c2c09e8a70817f02c40a38387028600340ad8707005a03ac47b80bf12120c144e58c930fd6311a05fc143011e0c2c32180c113e102c60a1808f0a3e0e1c01683db17660f5c5358a731dfe3d7a006c00d14d201740a1808f10f229ac53981a5016211d424d8adc816329a402e887914e6050c0478a6b034a02c405f400d8286023c0068a6b025e29a402e887914e6069466184e31e3a0d5405fc45502a902c60a1808f1dfe0d6c24f8aa080af2a741e287db12121172016c3870a3e050c0478c89005a015c00782fc80af29cc22a8a6b00a6050c04784d10162017428f8c8900ae0224006874501ae3fec56d80fb017e00f40a440b1805a015c2188143011e01740068f9514d610cc00c8f6900660a3c28f8c370162320407e403394d614cc3c7402d991200340a1808f14d6156c016803300323e5414780ed0286023c535802d025903b664080b1207900ce0a1808f14d6003401980e7894604ba019c02d01ae29ac02b800d01ca03cc07d80e705c607ec181828900660c1a073c14700ae050c047803b0ab610cc484838701ce064c6788fec81cf015c07d80e50286056c383802d011e156c6448a6b1dce29c42188433121202240068a7f03ba07f405f831317da03b402380e7190a17b45228ffa81db015c02e800d01f63224044851f060e23140c140d79912050c0478a6b14e6134402984550e8a3fec4b840bf801a017428f8143011e29ac774830117ae00c44628306805b050c047855b15e6015c218843300ba02241c3800d0a3e29ac007801704460d940d988792036146c64080b1060e00b401c80fb04b201cc5e18bdb03b900b60a1808f14d6051c02e800d00ae147c11180ed070e2ecc579851b06ca156c1838047017e050c04783cf07a612bc25c802c817f2a743ed80bf00ae017443c8a7114d2275448488091ff21f0205fc06b040a07ec57d40b19d16180473b80eb1c4e051c2d78dff1bd6328402b8d990286023c5358ee71a1e347c64b805d1812338c667800d1702045c68e88111e72317c464843108662d9c7ca828b14fe314c7f28a611a8e41245a28c6f18da348c68d4057992e051c0758143011e01746048ce3199e00340588ff5022e05446878d1d1bd629ac7138d9900ae41245a28c6f030e39dc0758e27028e16bc6ff8deb00ba333c6468c9701621e9c0a88d0f1c5e050c0478c0919c600347fa81171a3a36644088f3918be056c05f8c890286023c535846b17c6088c81e40bf9d1618044648c6d1b6202340888d1a80af050c047805d1812338c6678c9701621e9c53081511a1e0224006815b1a8e161c02b40b181ae051c02e808917121f6c28f8387078a050c0478a6b01622ecc1e980bf149a061e53480fd90f204b205fc143011e29ac40e8f5e816301741128a7101ae051c0448b890fb6147c1c38d370286023c5358187149a27542df881d0f6229cc7af84d100a60cc456d8e551dd22b3c79e8f49016203f405f41878446050c0478a6b14d204b60968a7281af051c28f8387001a34dc0ff8a711b32241c0a8818b01d6389c0a38d0f0286023c02e8c0919c6333c64b87a714c237ac6d8800d1fea045c68e8d5b0b422d146378e770b5e37fc64683751e72317c1c3851f05a629a4640848d01ae346c4e0818d1cee03ac71381470b5e37fc6f5805d199e325c3d38c8d1a1e0dd479c8c5f138229cc0a1808f1dfe39dc5358d13030d06365d98535030d062e0c6818b0286023c5398eff044606441988c16832329ac0a18f5f011d06360a38a71120e017428f83870112073417d88c50bfe08940c1418b828e0174044851f070e0f140068143011e29ac5d986bf079e0f4c63c41879d161804636418394d6050c0478a7309a2014c22a8bd71ff63ba20a8c14700ba02241c3851f043e02e416282fa801b29ac0a1808f001a03e67738d0e801b060c0068143011e29ac773876500ba333c6468c97182a2e340a3851f14e636c41ba84d101f2330c43c84e3050a3bfc25a84b9154103e63008e7701d6389c0a3908b1bd601746678c8d192e2e346798d1d1b32356c756807518be2324671815b14d232047578111157231bc2aa80f918d900360a3808902b6147c0a1808f14d63a2c2668a7300a60cb40c3800d001e00441ad8cc30c8e0a1460d836714d211641c581510e0e151c1df4187828e147c0a1808f203606161c38fea8307050c604808e82b7050c0478c0914d9055653580530286023c2688ffb15b9051e0a18a6b011e29cc1bb8a6900ba21e4096414394e220244e38a6f043e29ac2a6833881f3300407c40b1816202a40f4413d8e0e1822097ca69124632b2096c4d11912014c22a87451e6a0cc41b0404f816e013a07cc8df19c62abc07c4111999e2984619845281f33664667884f0a6210da075c1f914de050c04740e785e60a9a06bcccf09d2114a047c08f14e102fe12b8acd04c102d605c812c811f29ac01280bf14e6023c05a40bf9b12185a047c08f00ba21e2047ca6b011e0c4c05f8a771d7902fe012808f035607241d98b4311fe0b4c44588070f9e06344778dd1017a271c505826b123a1eb44ef82ef08b61102047c08f016b2d0c534408f817e017401280d710f2) (ReplayFast.packedGroup 6 0x1abc1304339831e1d1c0a8433392861f943e3432d903623b2192c6d70d921e020b7c905068e1e840b743239cf63a52186c699064503b60768ea506ce3a32076c0ed06ce3a42076c30d01da0d84737430d86c639f2076c0ed0ff60d4472140ed81da0d2471640ed81da0d0470d40ed81da0cf470240ed81da0ce46f840ed81da0ccc6f140ed81da0cb46e640ed81da0c946db40ed81da1144186868681db03b46d04377947e18821baca470bb50dae6e18dd686d30c846d543679cf20d8e735836186a20d8471f86911c9d0d862d18e5c86a338a41a4ce170683380419ecded0673377c199cdc9065b36cc192c0ed1b390c866b68320863f35ac18f431d9ad20c72191cd65061903b625f86930d2a358c0768d7286431fd43fb80ed1af50c7e265866b01da35e218ec4a9098a03b46bb430d88fe120c0768d74824f29d429a812685ff0c4c40787e70f9104b653a83a1025903ee19e80fa85fb142c53a415b923e056a17dc09d14ca187a17cc34112610bde481863b02250bd6535817503e207b2177c9b9164e26ca168c30f072219a215ecdc510e6371a130c9c904c10ac648c88ec855b10bc21a85510225074e534816905a6074a152ca711006271c41742a394da1a3439f8734853b1544182880f11d90a5e53584cd0cde149c339428994e2202c48385b5104d0a1e53885bf050b241c0cc42838a4227bc28a427f8e821cfc0a8426193722cac4da425f85a20b1c4b4425d847e1d540c7423f8eae1d6c0a84215842608541804221858a0b6c3bd421d84b62a6c12f42059232247c54041fd9152190447641fb8fc206744cf89a31501073e48381ce83f3262c590898e83d3200447a41e7870e14420f2c46b0a150776574851283a329bc31d877e839f18ec0e0c80111e106c65188a2b1501068e5348793034506be39f873a83471abc003ca690dba001c36d419d93122cf44c6419994e2209c59188248327234454041919002062a0c7c86d10de2a020c6c85f164621720c5c89f123623da0c4ca690f261abc53485bf139e1b6a0c3ca6d146e1cc20c1c9e90a0d05be50b89d91491056e1a489e71462294a0aac75302a321c44358308829329c42de88711055051e1d183a5060104b629c850a824f142c272411994ca175a089c8ef165223ca088c7ed130d03fe44f891b11d903ee3eb89990ff903b66b78d710fdd002e0918025025100260058a55001103ae528800a81af292c00540c99482002a001c7bf0005030e3db800a81831ed400540078d36001a05fc697000d02d63388002815718c400340a18c5e001a047c627000d01fe2fb800680bb17ac00340598b5a000a02bc5ab000501462d48002800b001c2ce8004809f001c2cd80048093001c2cc800480030c34000402d83320012014c18f0009009602c8004801f00a4000400d801e00343ca800f001a29bc5358ad7042200b4087400f801e04b4536400f80fe0124012800f001a012e10c8ac5067229aa007c00f14da05540a84049804a0034015d01d14d5003e535800f00fe013c01281b7001a0ce410c8a6d02aa31aa007c04f011e29c44ea8089071629b4024838b009e01fc05c800f004a06dc00682e91f5a3fac19c8219058a2a442ab8563009601740448a6d02aa0fe42938c9b030e02bc0158bd71ed20672024c057022603b2015c1b7095e3d22007c07f001a013c012818914da0c2c0aa80bf009e01fc06b80eb00920e2c0158a73004a030c008800f036e13441ad80511eb20704055816b0a4e05bc54e8323063a3c2a015c07f0055023e0478c8301f601fc0278025036e0034688805d199e338c3458a611a8e03f2047cd9900fe29a407d8167011e013c6f580c11c4e29cc6d88abd0142346c72380b502310286047804f00fe009407d80c1014212e47138d991bd6003468881b7190603fc68e9049168a31bc73b8ce31702192468f88110b5e032462f8d1302b503fe02e8ccf1702403c6718fd701fb33e411b833881f700b4027807f004a003453880770142158c5348d27036e0e2c5368155094632645b887b91b02149c01d81f719e21f6c2c88c13029202c610c83388143013c012800d2039023e03f8a73009e3e94012407f801a29ba024c0fb152900365358617001a02c40aa8151017e035c4fe8a710112023c57b8939022203b437b80fd0616049c539805500ba134422a8ffb1552025c77480a1060100360478a69001a02f431d8183028e02c40aa815102220c446418c01182a03fc68787651abe2ac4345805d199e13a46f58d991702403c3018d1f145a21ec2368811209201d45a2804905a6023c6dd8a73207a2b2422a83888093023c03f8c6f102e01740ad8d1b0d4a401a006c00d0091061e00688e4805700340154183801a1c3a0adc00d130105560068c4a82a300342ba4113801a044a0a4c00d16d9051e0068b62825b003464e4111801a297a07ec00d13e503ee0068bfe81db003478240eb801a15c206bc00d136d030600685c6817f00344b940b1801a152a027c00d1e4100b644d800d805a056c0a3851f028600343838387009e228461a8a71011227542db85e9016230348008a9c809f00b402783e501620e1c0a1800d02b61c1c28f808f14d629cc7af8a71011219646068bed0d61013e0588147070e00b40ad851f0286023c5358bb30432089405f86410c3a130c1b88a7309a2))) (q (q (ReplayFast.packedGroup 6 0x12b610288f489372c3c24d44a9938e200c4de4409911a102224dc04f0476126a250c5430a7218fa24dc95d132207e43f0868d06110f460b186a684bb28ec08842018bce0802076ccf516ea2fa467b86cd165e2cfc3a18a8507a203b4414415584ba05540c7448394ea1f54568850c87431cfc1d0447f8c761e0a013c02706d911f669c87ba88f3204c478446f96ea2fa434485d1168211f201fc0a903d50096012803f0b9507866d781e088db212418643cb90ca2382160c527070e0f2a0d6c2e7035a0b2405c85690581079e29c81e688d30b1c6de43ad875a0fd2231c56b1945117e01d87bc88b70c746a24419817a242420c811287db0fac57383ec863b33dc18e430d99ee0c32229c94713c226ea228c0d1009a00ba166c5190a3a32e2154ccbd059a0aa4184444981520c1a223cdc510ee371a21cc987166a262221bc8ff100223da204ca1917490f8e0cd81970c8608321d1ca6d05ce09dc0548270848f2fb439041e9923607a20e1c24703850e36381870506090df604d844d07d50b0e16180d3035a1d8a194c329062d0d862b681b705810d16226800a867f29b451a86f914860e8439c4193919e064a199ca6f01a62b4a148ccf9052233ea190ca6f036e0f8a18ec45f06390c7e18f8a85064236b216bc31f1b510b1e18f8da6843b012410e42b18266305c08542a38ada0b1406381b7140902b644980ac853b201c1d142818dfe29d438086f3071909e64518332833f067c1be4275926e0d220b0c46f02c1098e448836084b3273c163421d92ba1a044b4420b926627844a742019cee0c8c7558861068a2c942ca885b105a180475341fb857a29c20f0cdc515ca371a0ecc6b5129626ca088c9e1022106d628f851682e710bc06289ea82df33e42048cfa82b3128424a850680e701cc2b384ed0a0629c40ac893502de301c0da8bd082df29c40ac80730622159c2b484ed09fe13dc282850302de307c4498a9d062215445378a7102e62f9453481a90d4e304c188855117ee06045f28a690352202c44f89fb11e211641f883f50fde050457e89e9175d06d60b489d512ce27d40bdcc13022505be0bd81590a0613b42b38073062230742b3856914de140c27b84ed00e605cc0b7417b82b2140c276856700e630620acc56914de19041888643060a201428184f709da01cc5fe8b9d128605620b9ca011406304c608864317fa15dc402815982b21f1a0b7ca6f0c821c840b7809d0f12022c606811282df11641f8891a82c306cc0bd415f8e1630120acc7eb0fde0aea06cc80f0f8e1f943f482ba81ab07640da85f0815b1bfc50f8a0e813f0584140821c80e715a40398a7114de190c1888641173a09e2039c09f095a036404485670ad229bc2a7855b09da13fc27b850514e202b4039831513d20c4453786ff01aa060453584c7099a07840bc8bab14da20041a6833f02b2284c0b9816f02961eac39082b103f61b0404e87cb05460e820acca6917960b3a06ac0d514de1bfc50982f314d6131c1a6804704150356534801d14d6131c4918bdb069901ce06a807304b2096c06d815881ab1a9c0b18a6902b2035450982f314d6080413a415997ba29aa056c31114de098c0ac852714d605c4353815f14d205cc50d80ac84f30c4421b4275808e2da20b9ca6f0f162efa056c52714de05cc353815f015a29a450982f312b628d416b42638dfe05660ac8526841b03fc48d88150539082e4d081ec813f036404485670ad2153c2ad84ed09fe13dc282809e838729b413c8aa304e905660b086a70152096a04fcbbd013e070a053c20b041a0d3204fca6f16ca01cc5ea8073013e2f1c0538a6f0c860c4432083051032254c3578a7113c2038e4e789bc81b3022418885670ad229bc2a7855b09da13fc27b8505094212541318a6901c61a9c1fe80d914de0d340ac8a7113ae05a449a855f0872110e5ce86430c8210de21b830488732f140e2c1c50356229c21b42d7926a283a071c26314d20c44537818100e62edc12d825901520b5c06d80e3173a190c320830514e210de48a834882e729bc37f8a1b126a283c0b98526885b0bb420b417382e624ea211c78b0f221eea20fc1290016194c183412982620244094440d90022e4a205c42f086a23dc4008a70861b2a14186431d950a0c7218fca85063d0da6542836888131d743ac8308880f0c244ae87e113190fde4ae893503f10fce53782c9035a15221f3c91b11f10f964058b5087c70b942a4419d94de02e4174819c87c3136c26689ba87b329c43de87c10b86275c3a842c78da20b1c3d6431b8636259c6c543d394e2054418487d70f810ad653782e505690f3e0c08738877f384c2038e148453026c0914227844e08a4180419d94de0b240d08558817f02fc154819c877729c43ec82a4874b135c2c242b5836e0ad21d1c7e50fa224fc3e343a18e820c221c4c61b071101fe2de86d100fe19321c9c2a9053e1ce21c8ca6d0a7e05fc369438d85fa0e2629c8a6c870327a4268885c86ff1c544fe89ed0aed0ce60a8874b06710896112822312410df60b1817b82f61a9a1b3c163033e1a9a0d7ca6d0d1a06ba1b1c30902a21f8443342cd92da0b344b34361926e0d1a1a8c1b7034a29a41a785e086931f4417f43478fa60bfa1a0ca750a3e160c32b870d14d908be117822d06010b7e16482df0f890cf60bc86a684c3) (ReplayFast.packedGroup 6 0x14f206dc5051ece000460b8301001e1812054c4b914d6000428184ed0a0a2a741ff80730b91029e0398300812b0bcc14b40018ace15a42ad854f09ee13b428183ad012a029c53786ff0152000424f84ab096e29c453580db08b2246c1f583f5013a026c64d8a6d17ae28d40c086a105e60a5c50d89351cda07e446e812081b729c440e8313153a036c4ff817d14d6326c20083fb0dfe2fb45eb818118fe1ee40b480a50cea149c273876b062a00dc337804705da01ac19f88730fc203ea0bec8f102af24247e740db88163f3a054caf30ace15a453784ed0a060eb404a80a70a0a13dc54e8317079a036c4fd89ff01520cd43f7831314d605f405e8bed08121a3c0ab417d95e6159c2b48a6f09da140c1d68095014e156c2a7850509ee2a745358c9b034a036c4fd89ff062e0cd43f786ff02fa2bcc2b3856914de13b428183ad012a029c28284f70626036c45483b882fb1de417984af03d606040abc9e1130d04864ca815681b729bc7e7831701520c4c484841902262fb454e83cd14361532054c3d71539029e2b480950a0613b427b85050ace153c054809501ba15a428184f70762029a054ca711002286c06e8a6f0aca0ffc05488a90c8207f407f845907d6026c09040a987560c6406e87db14de02a450d8a7114de24d429280db02ae355206dca6b034a200407f8a6d01360fb422c81cf02ea314417683070cde00dc46180db0d3d055e4cb8801143629bc37f81570f0a273447889d30409055e3d5815a8153286c189864317da245433e831a814f286c53786ff05763d7204ac089075a140c27684f70a0a15a453785670a9e156c5798e4b012a0c4c06e831914e2392c5378801014e280c3858b010d0a29b4484856e814f392c2ac8157100229bc00c8b9701fe0aec1d580a7189e073c342880114de00645cb80ff08b20fac04d809d0576392c4fd80a914d5055e2b58306812b0f0403383c3121229c404a819113f6280c1fd8557121229c41fd8a6f1002392c0be83cd07aa0b4c5c88307014e00dc5d688f109ce29ac01b81a5008e1b04554806b190a0b8c0ab8e368aaf155c18b456f989e18322b5c0710acb0aec146cc0d032102a60d280a911860a345ed855f83021f2a2accb9105a502564848113083218ec04a4557895612dc2ab80a994d6248c22c83eb013a026c5eb818101522f222abc801039e23c405e809585a602522a6c95117be29ac204ca6d01360bb40ba841e875b29c450c856711260c4c28184f70a0a15a453788ff16020eb417b880109d2044c20e8945017a0b4c0448a0f16f22fc47868a6d0c1a026c6288a6a875b224c204406f88ea199a030c06f00c20fc21d3c3a707590e161c2833505751146180892108a114be3a483388a03366429644b18fce26fa091c09d024505d653681750da50ea620289bc86b70fc422c885c86af0e3c67e402f875200bc62a84b1075229c41ab881d112e00be5388643005e32c41d487cc805f0d6c449864314e200bc5f3435b94ea00be1d48357005e0d6c3218f471e5229c447f881d0fb22a0c41f444f8aee269a21fc8010a0110a6444850c86a318ec1a843bb93aa29c20cfc60d033d0ea632f8ef314e227541d4856711fe1f642978707165a3c3c08943a99e5e29c447f89d50fb23c0c715852f1e6101fe03f8a70805f38ac53683a9005e299a1d4c02f1e4109d64ea867b128a157a016ca7106da20044398a82805300a40168bd6805f0ea4017419f82ea09f209fc223033d00be01787db0ace29c44ea8e2b14da1c1c596827509d104360868a70805f0eec23b86130fb60eec53889d508ee04fc0298c1711fe322418081bb005e00ec0cc43bb87763bd45108a6d0e0e27243ed8a71165a23fc2978f12821b0db440088730f81020e041810c87773b9c77a83e900a61f6c2688357089e10a405d89c9121214bc538843f14da1c1c5968f0f121a29c42a683ba8aab204c10544f589ea29b22a6c053089e21cc1b6454b9006367a2a3c83b17d6395a288c2c70a210d8654483608a6313f442185308a8b0af46cd453d8032021416045318d8a11b2297ca71100220e43e0452d9b5e0af4427452b8f1a11fa25ec399089a12f2294c21f1d6514964e8899512dd148e16b8dbc881323fc204451b8c46378228ac3051396138633e89668937087c75c422d94da14e411684e0809f126c02742cf859e244a289cc3d09ad111e6f48af1088d122e245848105f914466de8eac888f0e3c2bf416f9b9e3704223884d02de11b2204c409160220143f58b828a133664284450d923610da285cbed0a0114264258dcf057913f666785b108da365c27e446394de087c231431f911e0c7a215c42b063d0da64478368898710ac1b4430d93c2130a0d6c22b0359079e0f38a74858715b4161421d800a0872151c21105450926124830c8a0323fc1f3407d80fa1b8227fc1691d0d0976347825c89fb2dfc18644f58a72383a279c0570609092642185cf109108ee0ed8d4c809f0924027823b080d046602a811889e336e46e744eb806a0c02274c8ff17da044a272c8030991084e536821309c305e436944df8ca6183226ece071c8d136e4ae898c863b0c7471d44d79a320c72265c5bb0da1132649989e110f9131649e894e8987251c11fc6af01c5055611f815486eb0dd42e644bf86262fb225dc8ff101223e2071c80301c5)) (q (ReplayFast.packedGroup 6 0x4a200eca6b0a0613b427b85050ace29b40ba809b05da314412580e514d629b4176821302ea007403e807881cb13d4054c527078605042b2407989ce34ca035c00f068e15a40078a6f0ace01ac53884e88007003c40781c900061f9403c406b800229a413a8a7080cf000453484f70a0a15a4537831300ce01ac0548313001e15a453785670e2615dc5f683e514e102a664286430c8227f453e818117e22f4a035c2f300ce0c4c00784f70a0a15a45378567143201ac32186410ed21dac53e8a0f03021cac138809b14d901ae0898c3880cf0c4c007800114d2140c27684f70a0a15a4537856700ce27dc03587db0632037453889d5142a28444b580e5011215941d580a910021dac390811301fe116407583ed013629b43d489cc815302a432180bd0c822fb43b08a7d0f5e060434781c309a9039650d8a6f190a18ec05e864117da27f433a80890f021a3c16d8a6d1722317455a83ab0ac902a65378a7110020a1c3e1872104421e1c075869f031e00ec3d2406b94d6003c28184ed0ace02a403389f706260004534850309da15a453780bd0c822fb44fe8fcf0cea003c28184f70a0a159c03540a98226055a033c313001e0004534850309da13dc282856914de159c0208a6b00ce022458883c11e2a2424089841917da01ac33a406794d6000453480410626003c28184ed09ee14142b48a6f0ace3c5450780670c822fb44fe86750f02060439586d280cf0c4c53785ef0f861f1435689fd00ce02561e082ac80d729c4484840b03221164347840880cf022c3c4824b013a1cbc62840418fb60eec4b3400f94e200045348a6b13aa20042b48a6f1406229c45489fd112602244fa89fb13fe140c27685050a9e156c007800114d215a45378a03114e22a44fe89ff09ee141460586830aa229f4020400f80d60b6c5e08b911d4605a465e89670fb60f046928a9d00ce242427383fd1936149c0398315001e05ac17982ed05c605b4536839305360f4c3a7829880d70004534856914de280c45388a913fa27fc27b85050f862e7433d89e30083060468586d2801f29ac02389d5190e0e6c0c080e514fa01ac2db88730da100065388809001e159c2b48a6f0002140c27684f70a0a02240208095001e310204acc0d083a308c044828c80831414276800f0ace15a453780010d0a0b4c0448b911d46140c4778c13198e01c40be400185a6159c449889f012a1f6c05488a90ad229bc31d8a03114e2fe427b8503120e23c422c8f5300e615a4537863b001e000428184ed0a0a153c2ad808919122a7408a804081b711245eb40a99126003c28184ed0a0a0b4c0448ea31a4a2e44033817c812b271c4fa89ff1ef6003e0078a6a80f3140c27b856914de045409080d917d9003e0078a711002286c24f8d3901b607ac00085030a0a15a45378a970b920c440b0811502d22eea007c0db03d602a428184f714d60694266800f026604c47bb814d0511003e282856914de159c0078a6b0c7602f4000850309da025403c8e3108b2052422c8893086e29c20a4c3ff010a0f142058b9d06220c0401a82d31225025600080731d7a29ac25c8a96801f036c2b485050ace29ac1c8809514d6069406d81eb0002140c27684f70a0a15a45378567001e35241ff808514e2116460681c0801f01cc7b38af50b920c04491800f084502560bd890901b615a453786ff0f8a07ac28184ed09ee30e453581a5099a0bcc3378c3b15ea02540a4830682f729bc08988a711523d420a4c08507890476321864102b1036e2b48a6f000207ac06d830b0c86205408ac0a70a0613b427b85050ace3d9c090830107e201cc7ba40db8a0a047408a8a6b034a02a43ed856914de1bfc000850309da13dc2b3854f0ab629c4400817b07620eac1ff83fd07f2326c090807301b600d415884c1098e149c5eb85070bbe05d4052818105e628d43dc85530e720c940a4826f07ed05ee53887db14de060c454864102f5060e0ac8a6b062212e42e4415989f20c142a882fe823b045453581a503d602a43ed856914de1bfc28184f70ace18ec770878d023a29c40e78801120e116434285e51ea615445fc80b502b2248c495828882b329c42b3856914de20043428907039e0744179815903062bf441a81d50b861ef2144c1410575047631d88a90226241c538411594d60694000850515e6013408a830f11520c040b1833d196e29b208ac00103d629ac02680a70a0613dc282856914de159c1448643102a0454144856914de1bfc35b8ee0822b3d9c090830107e201cc22c8115023a0214478890916dd0a26535804d015215a41448a6f0dfe3b8427c82c1114e0ee2160c7db05fe0ee2144c00103d6029c28184f70a0a3d9c090830107e20c440398459022a04742a8808508162dba0f5c56914de159c1f181eb0c82227c37f8a331ed507ae48d889f102623b20bec4e7000201cc69a41718512324433e8550814f024404b80a6824314147b383ff014d036e05b803514fe2e3c16740a98ace02a444980db14d630e40898a97017a0004409841d1c6201cc75e40db8ace02a4449856914de2074535850309ee141406d89090832104c0c5812081b714142b3856914de02a444982f7103a29ac000850309da13dc06d81f103ea0b040428073182e29c447f850d083a04865f8840881b712ac53581a509da2f5c06d807302e2) (ReplayFast.packedGroup 6 0xba40298a33113e2c64283800902ba21bc0a886eb02c20304326808900f9058654089a5126a264a0aeca6907e617f410c8654800f15241f982db000d056610c82c50251055e0c08bcc82a729b453780b914660b1415f82190e72061c30d8338801321bc536891b0c36054c155800901821f2c3268219059204a20a9c61b0326231a02cc89f1236031c02c832c828b251c19689e102890526063891b113e27840a481330f2905264a3832d028b0164177413b920e18e40f4413587062bb2063c133113e246c0638135102a23e402c89e1128e29bc2b680e314d206745354135902a251c4f088f900b226ca063c8150fda246c09a8a6b026629bc2b680c71466227c0db8b5f128e118c3d1413588a6251c4f088211366015c43441338356065c0514129817a1dd42a441238a422b62090c18102fe1a82030c53901360bb4329812500c20c1a08ecdb50a6a10e2020c28b008101ce53880730f8104562df87930cb5019e0638066820b2a0c1ec40f39dd2114203fc07f14d10026004852e81d724dc25840db911210fa06cc44714e902d624d8a74816729d40ee82fc80df0e74037409f85e6048a009ca7100262074264409980760412009ca6b084a109c1ae835f013210942108a1d06be0d7410a8012813329bc11382b480db2784254401380263d8c04c8a710026227c1888a6b038a2fb440e891b11f2241c2138421082a106c05a809f14d23e340bc860505a60d9c01b806d129a31ea04fc31114d607145f68f630546022404f837f00aa399204fcc851eba0bcc2908ceb013e02cc29340a393c2152a009c0d914361bfc04c831114d629c40e28bed06be05e4212801301461e2c34189d517ca1ab42db82c30f5d028e5348367129a11dc1cf84fb0a86084a009c6ff0622004c2a880a30af23b8a06cc09b14d602640bc841b0842109c06c809914d629c440e84270842106c05a8415126a36d47c5817905da02cc06d870b19ce34dc183809e81b30bb405980d881cb154422740db941a09ec2938f88816b05e4188889301360bb405980b50942036626f827c816b1f6444982790a150266213892101320b42059c09b068902b649e8c76815324d450d89dc814f36d414140a58a1229c2051c94d0c4629d41c6879a813b02241e08ef8812b29a44e785bf034500e601c8102810b02d4279407d8396071c082407b852a059c12b407986320ca2039caff0f49019e162836080830b8c09d8302807f27844998b128017034c226839914da0b9c1be84bd0136002c0a283a3060d00763f787ed07dd003e193830080071f6c1e1400194d629c403d800f0a0613dc2b48a6f0ace000403981310082190c05e8641003a000c2b48a6f0dfe01cc0d9800f0a0a2bcc0ae86a714da060405184f91d8a00fc056871d0f960274630845900cd007618885e900e60214007850309da141400e40418e4211647a9891a803b0dbc001c169122a0072000c00f0ad229bc2b38003008201e40008a690ad229bc01f80950cf612fc77440798c82190c48a4003800624d401f4003800229a4001856914de141427681690d06083c585867b00f2003c2818567014a0c4c03e834f0f861c542bb8f150bd227b42db87db0f4a20f2052cee900fb24d404a4079801e159c39080038ad229bc2b386410c8605a4007800114d2140c27685050a9e156c33d8683122a01e45f6808906262f64774800300f90256276803f01120004534867b14e2003c281856914de159c400809508b2104c390843703fa0f0432187db02b102565388567100213b401f8169011214140008a690d0633a412d867b001e140c27b856914de153c2ad8095008e0134180831317da044c07f8c0d198e3d4c4618c9b01b5025600785670ad229bc5388079000229a4044803f0cf61a0c0b4850509da140c2a7855b00f901e601f800114d219ec538856914de2d845f687d100f101f6674807d06922fb2035ce1f18b100fe044801d000229a427685050ad229bc201803e808323fc089403f94e200045348a6b001e140c276856914de159c03586a9007e04c4059807100c630340898208807f15a45378a6b003a003c27684f70a0a1d7c039856914de0004534806b0d521ab453889d514d6003c28184ed0a0a159c01f8a1b1ece01040a9403f8ace15a453784ed0a06003c538806b000229a41a78a6b003a14142a7855b19d202543208b6100fa011c0898c0d0a4e326c461803e812b15a4537800114d201ac538800f13fa0d22020c6a90d5a0134180831300822fb4274809480fb1c845948b7280f300045348b610ad229bc08e400386260134001406b94e2000453489d50ad229bc3d785b7176215a43c08a6f0f8629c4000800f09ee141453489d50f5e16dc396834880cf0214007850309da102c690401d94d6019c2828a71003a00640398f6f000229a4535801900e63df200ec06700d60074535800f000229a428184ed09ee14142b48a6f0a9e156c03c8b6105c602247b38ee91f0a0f0c3ed86410e1603645f689fd1a1501e6535800f0a0613b42a7855b1002022403c841d181a326c2938121014a013464340798a0a003c7b38a6b0a0613b403c8a6b0a0a159c7b38ee90a0613b427b854f0ab602440538073009a34cc09a807d0956131c79e834d01e60f1203ec0b714d601347a48e89015101e6554804d0602048403983c50832)))) (q (q (q (ReplayFast.packedGroup 6 0x19f404581d50e4634e40aa82a912da2654050405d8a3e18ec538806500be077c49589e120c6241c00982c100ba0f141e489230fb60c641688801049e0204121825303520414079883d0819019628f89e114e201947e6408b8c22182c4ae89cb02fa32f2032c2f300aa418c0f681810b96017c4f0801314e216fc48382670582093426788011df6027c3d487ab01aa019450d8a23031e022c69c81d4811701cc3ed895712b20f040fc8db504862d3a032c78d00ca022c3918169049e076a032c78d17160f143ed83fd07f201940ea87230c3205a410a409f94da418c0ea8493092a15e2032c6110c16272c10e840680bb0ffc02e83c480bf418c17980550a0e019428f805e80cb147c53889c7101224ac1e487db00e60b44420405f8c7629c4179805520c6141c4958985120e0f141e487db1002093c1218253020a210441b883d023a23e40f48afd169d0176179805500be019409288011489004e02e805714e2241c0098a75013e030c4008a1b1df6031406b80c9031e030202ec78d14e20384483801314ea027c70c80430c221c6c38f80bf12560f1c3ed80ef00ba02a449a825e81df1ef440040bf83420bcc02a89e10b9629c453a88010182054441b80be818b29d477b879d11522452009c01314e203ba009c09f0a3e004a021c9070c760bcc02a865b027202e41cd401394e2038448381a50c760bcc02a83c5078224ac3ed8c870b9606044f088010f7a09fc41b883d14da103447c82f50ace004c57e85270906079c23a822f018a010a030c1f103ea06f403040d58e4e0e843f08438813f027c02b80d5029b29d435a85510159035653880d501df27847e640e185e6015407080ef0735035606a892b0566324a06ac09f034e18ec1798055190e172c28389e1099e131c044851f1a6e096c53888010302241c5c483c50fb605341a68199149a1ef416589d7106e20f406a8439023a23e412089fb169d096e2a7825a856729c44838fec837b115c22282cc813f06f402a809f1c3215a4294409f94ea286c49a839f09f629b46da8a71120e386431d878d10020be4159856d081a0b5404f42f99a6202e204fc2f3148a29ec04f8b9f0136248c5368c87146a157a17bc89f059d0bbe23584da85cf33b416bc5cf08b504c648d840a810704c404142d588b2246c78042d19f9a29c2115cc45199e33ca031ca751caa0362005ca6d0456002c173844d00c50b3e4838274859329c40e242c794d619bc0fa82f3079e2f5a0f0cead199200f60f08db8804f00f4013415794d227540ab42c3885e1812160c5c314e1071e0e38a6a857f148450d8656856b11b40ff8dca856315847c9410d938e043214ac29514dd0aae29a8455066e0fb214dc3870a6a39540f442998a6e085c0f4429593fa315a146c7d911fe1f02107c20f0513326c818420f94d60e1415d8301091e083a142c56703210a0e48d88a111d909f622c844d0e4109965368ce50b9e4092130c87f04c102ae5ab90031102311413240a18eaa0284055875b1502081417c427b9ba6332a0e1c2d7038509e616b8dbe84e30b1c0e141dd9a0a135a06fc44b01bd06a60d481dc83230e0c0c8425b85aa2b52036c93300d904a610c8128815b02b453a40eb8ffe03aa125cd0f17d6218c1ee837b049610ac68e827104b509de60a8765090d09d640083e684e3325c5358c150eca11ba137c44d1cc90986440826084cb347421542619fee10aa12dccdd19b21a8a12cc93d04c1092e06f8cdd110108f660a8765072d089e2808a70801336bc6dc8d990011088621a8108842b0b2c0ed420f809a105a0a4ca830291083653887a50da21f6c5da4191885e06420e4ca71088607240df8209814629c2096c893025907ae6ff83ae8153286c49a80a906122c7410e416d82da21720f4c51f0a82000480c41e59b9e37040f0884c83c711b480a41dd88ee0f420e8ca710b860a120e5cdb5146602ca0bac38702e9071e712841680cf0ba4033412794de15b4199409388b22aa2031ca6d0126018c13b4011802e004453a8471024d04fe239813e838722b41b581e11b7907065458fa0832730541a58c951cae064a0d9ca71120e20045388abf151e06ca0dac63b123610320d9c15109960f4a0d5ca6b02fe10b20aec7d7133205720b7cc3502dd068e11587c4833b090411e892683370ecc21b4193843e085c687831c8323004c504418794e216fc12c40719b5e0af4278406380c601c41f84183962e3dda0bec681080d05ee311857880a3120402841799012367a0bac535036904ee09d8a7482df241c0f4416b8f2605aa0abc15714d105b602e886682d71abc23f416194d216fc36c415d92de2c344b5415b8c46253469641598c220c220abc5bf0f5d054e0db835114dd00266e780091b8d01ee1fd807b0a4d052622f87c11d1d05161d984e8827714d40f241338c36232c46340c7885e3dc2060c6d1163a1ef2003c00714e101f60d5819700b3251c4f08e5880a3122420b40099b9e05bc43a8dc4800f278444f891b018e05140a4813314de04ec05c88150fda28cc18581970336016410688f700a20994484890511f621a442e88731042001c0db8a6a800f29ac174838100a60e6c0ab800902b6078c2738159000e29bc05c8455013d001e46387cb08aa0cac055836d02a20d545448006801329bc174805302ae054c3f68a6f0172) (ReplayFast.packedGroup 6 0x1410b80d5010a3e9c5388e27011e37fc6008ff5000a29b43628ab1047a2cdc4e28b5719c6220c8018d07063e366413880111bd616942d788b5010a11541c38a71192e03540d28765182a1bd4300821900aa15540368c830326015c0508da30086040473b80a51c163b7c62f81eb1c4217cc62c84d316ba419c6dd849900c234fc19b8535032a139c05e8037074e0ed408540a190863f842364085800a085c4f08005010a29c47e6842f071e08945044085802237ac002855503263fd453686c519061a2c4e28b5719c6220c8018d07063e070c2d289e11b5e18047138a711b323f3404782bd0142368c0218dff1dbe36e470583870b5e22d473b8dcf1c42317c0f58c6f18b2134c5ae824520cd018626c8b8509320aac22a84e71a7e41ac01b82f302360b7c4894051840a1c82008ca711012271c767824d0fb223fc3e08841107a00444a0893f17da0212008ca711012271c767824d0fb223fc4a78010800b29c4272800500a202cc02a838719de29a40d2826f1cca116421b8893025a079c23a847700c2172425385de81670014028805504de10a2054c9e102f101460028a6d17e228a402a8cef00fe3d9c53481a5070e014421780bb0c4631d4059851d0a320ef42998b6f171e13040fb87b9126613fa03fc26313c21bd40bc81970289001603f800514d21e2c4ea86831f460e1c29c82bf12ca1f6c2c18ee7170e07242f782ac800b01fc00280551002399422c80a9038a07f405140a98a720e1c059847508ee02a203fc09f00fe11dc23a8387015312d42e4409f8aaa29a2047c93313c2023c708407f94da1f74841805d838a39b4004c8a9014500166008ff500ba200410583df2006320c64b848d14d22ac472486a300aa01440368057057a37ac3008fa71b5e00146ff85af1cee305413b826f0eca3acc0618a6d19c63664687824b04e20284421853108d214b428985a51dbe36940048ead10ca22d40f58e0b0fbe2b0c45f85f300fd001635a89e1126620041c7891b0fda3d8c0758c3520aa05b467f8d53061e00140ad836301660e24303878880bb02a440489c7013e29b429b805500ba36344da83e114d2069c0d540a9813e11ac2bc8a6c8143041437a81970201027e29a809f070e14d40f4409f938e202402e9057136a015c080853516f5024e3208282811f246c02b86b5186a0a74123405d929a24f4059405186be24ba009c249044d004652d87ad02320dd4220400b811e017402a800b04321bcc37f8011013d002e028838700ba14d404780130f1a18ec3e280b5002614ac02b878d0c761f14060805d0a6a0404005408f870e0174538808f04321bfc09d84e4811f29c400980c10c76017429a878d0a561f1402b8e67016901460288a6d14e21bcc009863501dd0146047838f00ba14dc02886ff0681014631d838f00261e3406487c505ca01740bf853700260154060816b0a5629a402b81b9038e30d4028848b0396048c28b408fa0de29c2042c3b30975020656b8c2e80bb18ec02e8a750dfe1e34009878300ae053202ec63b14e20174049801314da028423d8cb280bb024c53686f314e2004c3c6880100ba10343e288550ad238d202ec0d5010a11dc23a809314da1bcc0098a71070e1e3402e80811ce232ca042c09314da1bcc0098a71070e1e3402e80d5144a1f12040c801120e29b4379878d14d202042df89d50d061c1c02b8161015204640b785dd06ee023c4a6808507d1023e4ea8801120e29b4379815d011e290c0d780e901ae1ba43738a2f144e09b4256405d839e215402e40859b6a290c04787d710d620c202ec801120e178c2f2805d010a1e0a049c0d50126159c3c683870026015406280cd01a2034c31182810f89024e176809b14e20154784809281ab29c427240c5889a038204fc09f14d9023e53683a1061226c4308808f022901260f28df2800b278449989c70fda012400280d50d0203cc06282ee820b01b416483b881e7035405380e881d7227407540ef818214ac499805720a903a6024800513b90386176822881af001417d81ae813f0bb404f40ad99ca02b453640d58fda27844c8829f0221032610c81a28187030c3628d02818b36d44be82bf12d9030e724826481831bec35a852a8027004c37980c10dfe29b410c8d2a8183004c3b386fd0df629c46ac8fbe817f18ec17b40439b46010a056ce4905cd02a613482670db1028653486830311027e2268a6d045a1ca4114409598de316403fc4d316b9010e13c81e080272b5c009878d14d218ec7048a690d5e1e345388907012a16fc4e78187008601fc0ac4081810229a2045cc35059d02063418156802729c4404801280cb27840ec4013802618ec30a8a7100ca1f644e38073010212ec41e4081945222541d9864f09c101963c680570b6a010c70c401380260e1c1c580ac8027004c179805501d1017e4ea902a80bb044c02e884715f9017647888ef10a22bf2009c05500260934160826714e216fc02e806500be24ac2908a75120e3cdc45388a919261f6c28a8823103e094412a814880bf148453a906314e2241c179878d0b9607b44f081811e6e15444a884fb01ae3bec02f406580ba29d4538806512560f243ed89c7015a24f40b8406585e6015483181ed0302172c4f0805d14ea004c53885bf120e099c160824d0f1a3bec50d893517de03142a880d700bf)) (q (ReplayFast.packedGroup 6 0x1ec5588a69114e22a42028a71127a38444f0407b80a206dc645805100f62534761893d00f702e43cf805194e215b42b48a7500f6229c028407b8ad229d45588a69058a251c03e830d037e065c33680b9018e29b2028cca919562ac453486f1036e2d2449e8809058a01ec6548cab156229a437881b7169223ec48282c505d206c42ba8b5502522844028407b85d223bc47b81290f36284450a820480e7022453882d300e61f041068909182600ec081834d029601ea067c0d51bb1033653a88a90e2a1e8a060ccf30181032e3858005019627844a381c90c55032e26880530112121428f8d9103922c12064c2c505b60b4c2ae8a688153139c0184095806e00d429380a8806334cc1538094800729c401889cf0a4e000c3d640c784220c82056c0bb085e0422002c00514d501266cc804908da40d2035ca71057a37ac26e806a81530e14180407d93c202a2032c46d009100f622d901500b1008e753803c8037008c00d821705da14e404d819e80b341b416b902d03b9004e53a8933146602b44f08065137601f402c85610026257c5f04049a0a20122062ce470a8a0122040c2f10a760202061ce7f064502b60568a74818334741308070816b0a245354025804a29aa02fca711002017a008cdff0021017e02f8a708167333c6408ce31ffe29b453481e309f902b638a88a50f4501060f982cb0081021e1c3808707fe0f0a00ec2e901960072055cea91291025e4e483a8800b001453780b90156001453781a1012e0b942e24097812e29d453688cc815729a404b8a75127a272450d868313c2204c4de86b30d562b2c3828ae114e102a620280e2812f00145378ee7012d02964d789ad130d025e00285fd007f29a4409803e8103115c1d2406b9bd6316c0358e131c2a0efc432840f056a089a03fc2f305d21e02030ce7f00c101c66d788b10a8a09c2030c4d31d3100f60768cdb1702327c2468cb519ae1a8c68e84691d5a382c7108c6f09a63a5c676845b1b4636e46e78df31c0e387462c8e7f1d263aac41686df01be22041b482710b4a22d462f88d30b821192009c2b114e9002e2a782dc800b035401e8005002604aa002c005032200f2002c03d002604ac536803d002603d40098a6d1d02001453887ed123627840c640058016001201eca7100262004010c0930cb2028a009c555007a004c5f7807e802700f401080d500260004067403d8aaa004c06a8a690462008603880210cf20184536803d0af1018603889351436004c06a8232804329a4038806101aa004c53881ad00410186038806080ff229c4548a71015101c60098ec3007b29c406a80130ad229d4010cbef0079007604b843c802729c400980210619004e538807f1c56035400984cd05da008453481a5126a286c37f83431002026c29f89e103560a5c02a801c80bb1f8443580fa802715540108a71038a029474586010b5e37fc03f8e2b1b5e343c60a8ca719063fbc8018a691562008437f88e91c921a8c68e8d9908d22d5c440831f04e229c415e8ed3116a39dc06a80811bd602847058e21117e23244008765000206447138c6f09a63a5c754801300420172009cce5015a368c03883af18b239fc7498ea7105a170423286df1222243c08288e10bc6325c4328c01002502965f780088103281c00081c903220202050cd9914e236bc15e8510812b149c1c2407f80420186536805d943629c402e403d9152229c05140218aaa29d41c38021007a29d406a89aa807b035453a8021007a0e1c14c403d8b5e37fc0308deb1a1e36646418b8116ae338c53686c51106130c03f8daf14e20af445885a5116a29d406a85671c4e29a45588edf182a1d947f79003188a34742348ead1c16388463788171cee134c04a863b18023ff401e8b4b00e20ebc62c8e7f1d32236c10088e110ca089c64b8530812b29d406a85671c4e16bc6ff8a7100fe0af40308deb1b3236bc6878c83170230547f79003188a34742348ead1c1638846378e7709a62d5c6718a6d0d8a220c26188b10b4a22d440b8765070e153c2ad80210a6a133453481a515623b7c05085131b4601c41d78c591cfe3a6446d8c970402238443282270a623004659813f19120bcc107407f94ea00841c3853514d206544958a7501aa0e1c010897a80c329c406a8a75100223fc1c380210a6a128c3ec89c71c9a06740f4402181aa01fc5368095190630547158d0f00c2389c5348ab100410256030804794e2011c036407f80fe01847138c83182a03545348ab11a1e0084030807f1c4e320c5c08c151fde400c06a8a69034a2ac46878dff09a2014c7158ce30156311468e86011cee29d41c385af1bd630547f787651dbe343c6cc8271192e169475788b51c9200f462f8da30086382c7108c6f09a62d7462c83af014a14c42c940219b5e180473b85af1bd62e045ab8fef2006220476f8a751bfe29c46cc82bd0986325c4588eaf0b4a392401e88b50d46368c62f8d1d004101fe0308a7100fd00860388279075e008404a40a19fde392480f406181aa1df201ed0610a2500866ff8ac31c1609ec01e8f3a803f008400f80190176031a02bcdaf0a460182023ca71138e1adc35a8813076605140cd8057127e20d4233401d803a0d6a012c047004a0e6a047c47d047502163ed8e4c80c33ab42a2804280af0a3453840119bd616bc1e54005813e) (ReplayFast.packedGroup 6 0xcea004c0bd0c76041a003c909120e27aa001ca711136000c62582b9019a26dc0514003802a29a400184e5000e2a94535808905a6226c536809b00da006c35a86b70046002401c8f050d3e313c109827d006a00b46a18f8a8007204c001801f14d2001c009401f9026000c00f80548017001411b801702ca2acc0d287db008201a47cb800b138e156c30c8cb91826202472681d4808b24cc03e40398a72039453a4031992e00145fa402f992e00142c54001800213ba016c06314e900a60008460804f00041ca40258002143a011ce6714e9007e12c8a748037071453a401780022d3a00ac30d14e9002e0008c7480130ab453a400381fe29d2000c0d514d6000c02984d1003629b400084550012002c80e8c89005e3ba428f80cb008a000c0058a6b0002407428f801b14da3b9c02984d10446072435d400b800a29a400480030c590026535800309a20d5422a805306620db40378ef10fb60e7400b8015000a006c5368a350002147c5388873203a02240e0870b0392032c5f8880101fe139c0428307004e016c1bc800914d20b840d2800b0cde0b1c69c82f100e500261b68a7110e6017c01686af12121bdc081400394d6000c0d28a69012229c2001ca6b00ce147c1c380031fd6006c53680cf0002007c004846b0a6a1334040817514e22004012809709ce088c03d8089191200c453580670a3e0e1c0018feb003629b40678001003e00242358535099a02040ba8a711002009404b84e7066a088c03d80891912008c05e811f023603fc1f64023839a00a42198a69003629b453580cf0002007c0048535099a0204538880100060c4c537870b004619045f689fd0d1e345a018c031017a03fc1c280b50a4e40cc219803880630224110818b006100a6110891303160252012c335062629bc38582db05a60b6411a8a691f2a00940bb8029092100961838023017a190401289fd00fd008e07f8b61016a0e12001c0cf001229ac000846b02ea088c6448a6f0046000c04b80f7009a0bcc699400380ce033c00d8a6d00f60024535800108d605d4538801f1002008c21a818b14de088c60b8499053614d40448c89070e147c05484e705e60134489803b006a000c5344097801229ac0bb84cd000a022428f85ff17ad013600d8a6d0e160322011ca6b0012019c14d804d000211ac0ba8223182e29c4400853500f6006c536801f0112322428f80cf14de0dc44f583fb14d207242668005011229bc07f8b61160a02a2004c097019e29bc0e48e8b00f63004535801b14da019c00f80050eca0e1c2d7851f199e338c7f58a71100203fc0048a451212304c742840103fe008a004c067019e29bc0e48a6b003629b400f8005070e29c440080ff0b5e338c03d8c010a3e3fac1648e8b199e1d9404281ff00121004011400983920e1c53888010112147c1e28bf30011025e53880cf14de0724400809717e622a45378104812f01ec00280891912024453482d310f213ac34f4091819e29bc18640239bd637fc53882bd1b5e343c6cc88011c4e29bc73b89e10c0201747648c15040e298422d8abd1c8e346c2628aad192e320c01140858a3e024404383ff01ba2baa03dca6b003629b400f80cf14de18ec53888010bc6241c2f280a280cf224c0678a6f003608e4536401b8036015602a8a6a8037204c04d8c8914d6006c29c82ed019e29bc0e4800101fe147c1c3817b016e0a9c20f8a710a4e304c5224055803e29b41518a6f0109007e04b8a35024e1c2c00f838b073215d200fc007012e049c3858a69003e2d8405d82a7117228d402a881d06be0d7420a8a7100ce27540448099024e1c2c51a8c8912420d941838bf107f601ea04cc70f0aea235c45388a913fa0a5414980990f5a1f6c04e4055812e02ec22680550ace04d202ac005024e1c2c0038a69003e2d8405d82a7089a28d4387857511ce229c454842f011204d44fe856d18ae0a4c04c88a7115227f43858a350e0e01ec37285510a4e0edc02a86bc812f29d4045c76f010b001c04f40798076164200fc01f0c82190c0038a6914e2193c4f0823e803f049c5354007800e086c15b800794d6001c53a8567070600141ac4007800e0e0c00f82d3011229b421780bb089a0a1404d90050822018e536809b05da0014139401f83de1c2c51a8383017622e477c800506a5001e003889d11420822003ca71010a29d41c78085000e036c1508a750ace0224217851f125a0f6c1e24007800e0a8431d80bd010a0b4c53a813f028e11ac2668567034a0364031801f1a96089403c8f76800f29c432086431396001c5368a3b054218ec47588d9017a021453a82d30c120c4434781470fda262c4e3808b147623ac46c88e318e204cc135895c8117353c044842f0fb602643d64085800e29b444f8a350e1629c405d808b11b223ac32086430c7624540af8357085e0b0c78d89c70109022e002800714da227c5388b63011202ec169842f055e0e3c28f9005017e09d40568cc7026e139c0b382571ed23082003c08b0ace1fb453a8f43113e001c38987151d7629c2045ca710cb201b405186b519fe1adc1878fc50116025c0b98622812f196405185791f8901f640989e1012d01460eb8a68807f29ac0288ab1007d01ee1b88a750dca355c1e2405180f60bac03d838b00a206dc03e8a75144a087c28f847508ee195c002820280fb))) (q (q (ReplayFast.packedGroup 5 0x31bc00080491a35002602080d5000e005c004808917121f6c28f83871a6e29ac538801f14d204bc1698d390d3e2004726401794e20024020808917121f6c00b8009008202245c487db0a3e0e1c69b800701aa29ac0738a710059005e00b802d949a200200bc015002e29c40a1863b001201040448b890fb6147c1c38d3701aa001c5358a69025e069449182d31a7207441528479126600f4036808f092e20d40538bd70302029200bca71001201040448b890fb6147c1c383c51a6e001c06a8a6b08d6133401480250a9e156c10c8153016a20041718a4d009a0d32004ce77002a389c02085af1bfe37ac00b821f1a1e050c06a8005004e338c017800905223f5c68e8031063e333c64b87a714c2116c0e18f3918be147c3008d99005a050c06a855b0a9e010400280090a3e0e1c04483c507f20ff45358037034a0b4c0b380af118a17642aa8050805b010c0148b451d1600b201bc143013d002600380410a3e0e1c69b8143060e002401b809e8013001c00b821902860224538890709ce1a7c00489a8809b29a4260812e807b001c0a180d514d6155424e812e802f033c00a814301aa0014020851f070e005c29a86011d1602241e28401004e338c2d78007008e37ac73b8031005e325c6678e271a1e29c46cc805d09863b243d38fd714c2347422d82710086004c5a28c5f005b31bc46480010aaa346c2a38064800f29ac06a80f914e2271c0208007070e001428f8ccd14e2200406a801f14d221e453581a501120dcc2188433121205043ed83fb1c9a0aec02d80f1152e12940ea401f82861552003c015000a29ac48d801f10f229c4400805b061602dc54b800711ee228461a80470a3e035432784b90052097200fc05f009a014c3b28c150c0239dc00a8e2700820014667802f192e2e341308cf31a3a01c46f58a6919c629840238c811d5e00f402b807518be23246d781fb0286366455e8e47157231bc00f802c80bf017c00280d5198621e402d405f870e29a40208089008e147c0a18373121204c453888a113aa33343ed845d0279016e02084e30a3e32247f5830080a7011c51d8e8b126600540a180d514d6133423580410112147c029830b037629c44008659189a14d41c38029199a0fec197837318261f6c0a781311f86024c21d8491117604f40908a690ed62a5c01a805b1a15014e0298e8a80b7127c0e940538082147c06a829b0309013601380d4808f03540138a6c8083050c00a8046807302f431d8082805b237c000402394e21344644805308aa330c3a28f350a360cc43ed810c803f29c400a80051b5e06d460080b31b32213c0fd401581aa022c53540138086) (ReplayFast.packedGroup 4 0x400d401980022db200bc001136d005600085c6801700044b9400980023c82003c89b000329c40a180151002008400f8007002e07fc00a80d50082001428f800b005218047458a6b1dce343c0048d991212009c67185af1bfe011c6f58e77005e325c6678e2714d2320c1ef812f10f2008c6798a611a7236bc0608d1d1e7224cc4f080a118be013c60a8031168a23247648eaf157a31bc0358000802f0354020851f001629ac00484310866242400380191f2a021c7b4828b051e1f6c0198afb003e29a40d281f70c3201e40ea400b808200245388909000e147c06a8af30ab600b401b80191f2a0ffc043828f0fb6002c4ea801700820024538800b13aa147c01b80870fb6050c06a8a6b1dce242402382d31012066472686c70daa00e462440179902005c29a8025070a08d4143819900763092005c03700823e5414580d50ab600240038019051e2bec28f808714e210c4219838714d629a40d281f70c3201440ea8035001500de06a8a6b000e007c0734031992e30545c68047000a333c22d805903660232016c00510f200da00bce8b0c0239dc00a8e27008216bc6ff8deb006200246cc80d514d63b9c68784c3192e00140138ce3199e001c5c081171a3a09c479c8c5f119210c42198b671f2a0a2c53f8c531fca298422d8043168a)) (q (ReplayFast.packedGroup 3 0xc0008009036e006407e40098036389c00480151b3237ac0008d11000600146678c831702403c345822b1a3a010c5a28c6f1cee338c32484c304e216bc0098c5f007e325c2468dcb08da41440628d1b004a018400880d5003e12bc25984b9000629a400c8163036e00743678cc3001e060a00cc0070012000c06a800114e201dc00f856314d2349c0db838b14da008c2518c9916e21ee46c08527007607dc67887db0b22304c00c80b0803f0354000901c8023089c00880c30c02007a00dc0d500a9000e537800194e2006c0008cff00d900060008002804b00044c040238002312a010c0010ae9007e00080aa8037) (ReplayFast.packedGroup 2 0x600180010f2a000c0008a6f14d62b5c1088007021d000e001800901aa0014000804a800b001453680230041002606a80010055001653580050016005c02240058012320c00c800301aa06dc0008d11000a333c671868b14c2116c07e400981aa))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x40008a00800400000004000400000000000001000a0100000200000a0000000, 0x40008a00800800000004000400000000000001000a0100000200000a0000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a00800400000004000400000000000001000a0100000200000a0000000, 0x40008a00800800000004000400000000000001000a0100000200000a0000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800400000004000400000000000001000a0100000200000a0000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a00800400000004000400000000000001000a0100000200000a0000000 (by simp)
  refine peel_all [29, 31, 53, 76, 85, 87, 100, 158, 174, 206, 219, 229, 231, 235, 250] 0x40008a00800400000004000400000000000001000a0100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800800000004000400000000000001000a0100000200000a0000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a00800800000004000400000000000001000a0100000200000a0000000 (by simp)
  refine peel_all [29, 31, 53, 76, 85, 87, 100, 158, 174, 207, 219, 229, 231, 235, 250] 0x40008a00800800000004000400000000000001000a0100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
