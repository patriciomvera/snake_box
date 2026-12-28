import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c619c31823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141b9)) (.fork (leaf 0xc217c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1131c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10218428821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1111e9)) (.fork (leaf 0x15226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c436869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x73066)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e841) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee15c1b817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1181f7)) (.fork (leaf 0x1422744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x1c22844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10aa13) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1cc32835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239464869)) (.fork (leaf 0x18628c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1101ef)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb255d2b8)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc59837)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda19431825) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0xd219c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d21e434865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1962ac45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf616c2984b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x20220438841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1131a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11018f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b837)) (.fork (leaf 0x102159) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3945686d)) (.fork (leaf 0x16224447889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c434831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0x13224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1121ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043e879) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19422825) (leaf 0x128820))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x117197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x72064)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1101e9)) (.fork (leaf 0x19224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x16e2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc217c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10f1c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11a804)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0654e8afe86ff1f843ee81d2869b0d34570437d82c2074a1bdc92303a5064e0c98ae486f32b9c40e8b9f102d0d5e3ca8b970f2d0d363598b8f0d610d2e3bb8b970ee90d1e3b68256868b127c5a984a0866b0d8420b432b897a2d6425f432995d60c9c5ab8330864f0cd457543258fb62bca191c2050b2d048e091871d15dd0c56140826086030b9c17081ce8117022c3288aec85ff2bbc24d84a3014a13240ea42fd95ce2a7c40a42fb83be1f4c387870685ef2b84134807b01950bd60ef870f0e9a1c1a178c3e307be0752172c18d15c90b76434887115fd0b6e5448a8d07250b66570808704d2032a16bc96912da076216ac6bb15c10b4e07580ed03a9097e326825f05a3109c57042cf86da0da40e742cd86760d040ea42cb9f1e3e7a115c22b1b8d0b061158dc4856b08ac6e1429f8456370214ec22b1b7d082e1058ce28537082c67042978416337a14ac20b19b90a4e1058cda842f085c66a4291842e334a147c21719a10a3610b8cce8517085c6664219843232e2144c219196d0a1610c8cb484ff0864659427d843232c213dc00b195108861108c5684f3088462a42778442314a138c22118a105160a28c368437086c613426d8436309210ec21d1831084610e8c16841b3024106821117f5099e1068bf684c72b6c45d425f8ca21934128425d856a22e4577425b951219343f8425988a6037a12bcae50f3e2e1c3ce425195c200dc063424586ea073a120c2c7065908fe0708ae2845736ec0008dbc84530624572422795c6037c01480e2844b26cc4da81d280ab2ba418b8055063d088e6178c31011b193c0468aec843f199c5734219995a077c65742179992332c09ac1350e4e2b9a09acae5026a2bc2109cce519ce083e0ab874915c9082e66b81f119b1082664c8c9718da2cac637400b98b6002c10a8221192608246238c5718ce002c11081451926082464a8c7b18fa31b46378c6318aa088c6224209990a320c61e8b27187d002e11282270442316410a8c4b043e30ec10d8c2d0432082c1078213042e08240058f9d1f362ef2005c00b179508261048bd8842f085c5f1421384262fc2107c20f1801082e1058c108433086460f422798b631aa112c221042a051463f8c8118da31bc62d8c6718ae3124111cc37185e2c7c618420d841a2f940ed8be6841b08345f44221989a078c6274215828a087c61c41458442088c10a8211041a302c6068c0517f22fec5fa8be9028a2f9a111c21d1835088610d8c28843f087c10e82191839087e10d8c2a843b304c0018c14843730840ee8c228433082c10a8c0e8417083c1058bfe841f084c1078bee8427085c1098be0842f085c10c8f9b1f322eea10cc00b1791085e1048bd6842b082c1088bfc8417083c1058bec841f084c1078bde8427084c10a8f991f2e2ee210ac00b178d084e1048bd48423082c1068bea8417083c1058bdc841f083c1088f971f2a2eda108c00b1789083e1048bd2841b082c5ed820d041e3e4c7c88bb2841f002c5e0420d84122f3a105c20b041a3e547c98bb4841b002c5e1420b97a2082656e8bcc80172b645df400980122dfc005420780122df4005420580122dec005420380122de400541f580122dc4005400780122d340054005800a2c3c00341f1800a2c3400341e3800a2c2c0034003800a2c24003400180022c1c00141df80022c1400141dd80022c0c00141db80022c0400141d995be2b6c57d41d595ba2b6457c41d395b62b7c57b41cf95b22b7457a41cb80162b5c00441c980162b5400441c780162b4c00441c580162b4400441c39586002a0e0ca43001506fe4d2800a837b235400341bb9196001a0dcc8ad000506de4548002835b229c00141ab8e7a001a0d4c733000d069e3988006830b1cbc00341838e06000a0c0c67f000d05fe33c800682f719cc003416b8ce2001a0b0c6390005057e31b800282bb18bc003415b8c5a001a0acc625000d05462f98002829717bc00141498bda000a0a3c5eb000505162f380028287001c2f280048283001c2f18004827f001c2f08004827b001c2ef80048277001c2ee80048273001c2ed8004826f000c2ec80008267000c2eb80008263000c2ea8000825b000c2e980008257000c2e88000824f000c2e78000823700242e6800a822f00242e4800a822b00242e2800a822716e400440fb8b66002206ec5950011036e2c8800881b3163c00440d58a660022062c4610011030e22e8008817b0b6c00240bb85b2001205cc2d5000902de1698004816b0b3c00240b3859a0012058c29d000102be14b8008815b0a5400440ab82960012054c1490009029e0a38004814b051400240a18286001204fc1410009026e09f8004813304f4002409582760012048c139000901e608a800080e302e4002406f816e0012036c0b5000901ae059800480d302c40024067815e0012032c0ad0009018e055800480c302a4002405f814e001202ec06d0001016e035800480b301a4002405780ce001202ac0650009014e0318004807b0184002402d80be0012015c05d000900a602d8004804f0164002402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x165e0fa89a68b2b23fc575459392022baa24dc49b15dd16460ef811887230e445764395872a2bb21cbc39715d90e6e1cd8aec88c707d4231439987322bb22c7c1f10e7d16360ee8072818f031c57040c981922b82066c0cd15c10c5e18b8ae88b17076c017418f831e2b9216fc00505bd128e2518aee89331264577449f893e2bba24ec49d15dd12862508aee897312e4578453589822bc225fc4bf15e112f625e8af0829b07c40a64203840614d20c5c18b15c9161e0ef87068533001c14c432f865e2baa18fc31f15d10c7618e8ae886330c645744585938e2bba103c20715890cde19b8aea865b0cb4575458394de2bca2bfca7315e515f65358af28af329d4579457794e22bca2baca6d15e5037e06f8ae28ae31b54571456783ba18ea2b0c6d915c5157e3678ae28ab71b4457142858da62b8a13bc235082100de01b8ae8843b0a1413b8ca11946326464b82090ab609dc6508209192e326465186e5190a32246398c5b0439156e57080f3190632246398c5b043909de13b855b0abe09dc62d821d18ea317413884ef044609b410884ff04ce2fcc5898bf48abf09dc6378c7318b608722adcc6d18e6316c10e45559a2a1eac68b455386c20bc41ce40e381c62b8a27fc4ff180d0e3e1c78f628aa30e3c7b0427784ee323a111c223186513be2778c408a9f0bac17782e30a0e281a2a2c1b10a89153650b8a1d0701152e50a8a190701152679e8f3f0a4e2bc22a3c1fd165e08021a1ce2f068638c22a2c1dd06da139a2a1cd65104e359a29fce7f12de3a0229ecd65105a359a29dc22703a902de5748317016e0c6229cc00503a914ce6d082871b3d14c64be8afe8a5f2054573431b86362ba2168cae9063e2c4418d425185a20942296c2b115d91206026861715c511de235847709022bbc295ca1b09bd147e57682f10a3b2bb41b08421073506460c88ae48a3704bc573888315c914565778a89151a2bb4158849a8a1f2bac171844d00811436517804f140d141e5178aea8a072bbc158856b0935140657782ad0992127a067cae1019e2c4406542fd95ce199417e44bb8e9a1d4c0e94287850e2b9c44b8ae2892b048c22f433386662baa1a7c7610ec6074a13dc4bb15e108662928494842f076c2fb42158eba1d5c0e940e795c608fc59280e684170f841ee8afc828b38bc1a78e3080171404281820b042e086c66382190016316c0a28c6304f6082463b400b84f6082410a8c7b1922002c6554503842633c2280ccf31a010a261098cee84370a2428082771922086c10a8c7c8a03329c13b8c8d190632146528c99165a325a13bc21b18f2316c10ec20d18bd086e106814518c9083613b85010a06086c10e84ff0419140e1118c348a0313bc62144ff8a0213fc5718c030c2e3012280caeb0a0213fc5718c050c2a300a280cae5180a014460144ff9806013460244fb9b5a001c6d744f79bce00146f444f595d237d41778df689e713cc5718ebb08ae3ae2279ceb908123aea253c4a715de3ccc5118f34894f3ccc22e8f34871f0e3c7af848d1eb90e3e577838f1ebe129c7ae438f871e2bca13ccf7f040e3e02110cf8700123e2210ac14518d208842778215188d051613c84f304460512279c4ef1889088e617822315c2022461844f19bb62bc41648dd88477359411d8d6689df30f40518c3e89d3325c64c86f90dee0762273c07f00e506365768363054a0e6a0c4cae5031202540c644e583b2078c0ea44e395e62a143e58a7289c3000417482a70541137e5078ba71411135e32387f089ab26a4269ca1b1419134634485fb0bed133e48f86430c75130e343868903a50d761ae8ae883032b9c57186590da2060440d41859e22134c789415d95ca1e640c2815d03b112ce57684b317522522259c94115d90616572845b030a1e62258c35f06aa0752257cae5111e1c9422d44ad9cfe3a0410f898315d912ae5798a6b175229ca122c371048912a65048b9b1421129e2ad84a5891a2bba020caeb059a07540208328816b0f3c05a83d4892b0b1c25b4493884e2ba2248caeb08a6011c196448d950e157c579417b95c61b4c0bd84838dbe076205ecae9063e015457784a3093602f4241448785a600d40644483814a075223cc42708521ae4570447585a6075401a80d0809f237446f81d2809b013c0268ae488e7132426581d482f72b8c369817b0d9d11c64e08aee88df286c50f8aef05620c5a236c2d707a211864bf898503b1117e0fd8b1b03fd11762868ae888b71e545724459858e2baa22acaf1057e1324228c4c1166612ea027c04f0c322baa227c6fb0dfa2bfa225c7bd0f862bfa1c7cf5d1ebe0e3c5458aec888320bc4148afe887f1e745c1879a887315ac1c9433186622baa218cd1b1a5d00c60188ae888572e1436c40e581ca2b8a212c94b15d90e0654c838083272b940c98b3305c9106e388870688333d1c1018f48843f39fc1f28e808147028c10f8ae2882b394c73344139d8e07d4764440f9ed2103a070cae305020382208c81d15cd08161028f72881f08147b843db87b62bb2204c99f08aa2baa201c751157a283a200c99f0c260e121fec6870c750f6e1cb8b5307310f263a38a2f078728345d88a0a875b1e943d48afe87473c442668f12871f3d742b68f5e840b3db41028f6e870b0e14571437b924a0dea1c6cab915990e163678b8f0da1) (ReplayFast.packedGroup 6 0x12fe578827b16ae12fa343ceef1e091a16040822f0a8d1a0e2c4857b0b051a0669d8d428cef12ec33b467f9aca20cc6b344619cfe118474041a78b76069c297467d9456002233dc52915c919e617c82f3039d131e0d781b1039d056e263815a8cef1c242c345838aee2ec42c14667903e199a338c67115e1022e045864d018d19d616980e8821b326464b8107820e04340ea46738b0e074a338c2c508a119a63348ae28cdf0684101466d83b20b5c335c8c512c919a614080de8ccf209457f46619cee3a3203ac0750b19196e6e4825d1b95195e50b8a1d15fd195625d8a088ca73cf42948f3e82b7131457e415982b2056c2ad465190460762323c64715e10a0e1418afc8c9f1d043a281d28c93350c6ac4647898a144c25f46418c82159a322c6610acd16ae570864d10de16aa2b7c863037512962b784a4856724444878afe84bb09741598aec8c7f15ec2c4857c8c7b028c04e855e8c77217c0ddc74310b1044657682af07be0e6a087c111021e2bf20aec5ad0b2606ec0ae46398e9e1d2c0e9463788d611a40e7447f936e2bcc23f8af08c6b1d6c319ca2f140d0c6618c8b51063906f62c281bd08e118c642f862f8ea22162246c48d0aae15da316c197033a0bc2315ca850ae902360468ae08c532c841cc447d858a166a23dc47d08f6073a2b6c087072511462288af0891b12342b68aee8a571d44295462795e62a0c4d485748c4b1a442b34623935e26c40e94621935e231c2d8425d84ba2ba230fce8d1d1e087c739861d9caa397a30dcaf1098e15cc29a46199dd63c0214fcedb1d5e0a7a30bce851d31181672d8e748c07396c73745d19c6a392a2e7c26d1c3d17367048e1e89f7382471244f589f613d22e5cd6b1afd17266b58d848a670ff46aa45319a7e355227bcd3f1ab50a4e1498d2e89e333dc687421384263422272ccf71a110a7614685331c6d0a3613684f71c4109b6272826d051a0a746e844e589e2382a136c4a704da17446cb44a7890e173c6c04487883217346b6441987fa172c6ab43fd87fa17246a043fd852614c4698429385160a4c68e428b84260a2c685421384fa084c67c435f803600642438ae0805f003c00681db008e0c04017435586be242c489835509c90b2e492864103ba1f5433083fc851328f4460420d841a0a22111c20d1912088c2538c9e84fb083413e82cb19150e3e20c838e8bab10642ea44ff89fe1752300cf0f1e4517fe7868f228bf33c3c79045f79e1a3c822facee31df117ce7718ef68be33a9416045ef9cfa3a4a2f6ce7b1d2517ae73e8e908bd339ec74845e79ca639a22f2ce2b1c81178e7168e408bc338ac72145df9c5a390a2eec2971c2908ae6c5822a8bb7363411545d99ac235da14dcd631af10a4669b8d4a8017002c6934289991209f2106c289041a3182144cc5d18e908867bb822084cf3ddc7bd421b84363442005c21b0016344a10ec26719f5086e2ec828905360a4410e821b198917661338cfe8baf099c67e42219ef20882102cf6b04090e3e7ad838e8bab3d641c745519eae15422e9cf550aa11066798841889ff3cbc20c44f39e5613fa277cf2709dd0b0675b82c0856b3ad415a44139d66104c2798ec08827104c76745339c3a13de2788e06852f375c14b42959baa0a52147cdd3051d13d66e7828c89e30a7427a84f71b9a13c46ee44f789ee37aa27ac4f51bf108ae6ce822a84ff366c13f42719b3209c227dcd9504d90a762e8829d09f6364c2998da289f713ec6d845d19afa173e6b485cd9aa6172e69e85c99a5a14c668c82939a0e0a2e1098cf484fb32741114213894e084c149828b197e326c13e4213842633a2253cc8705973174638421197ea084213ccbf304210886165822104f23e12110c2211f190b2e16584a704f23e0a253c2211f15106620c8f45094e3cea20cc4191e9d13fe27f8f43094e3ce227fc4191e9913be2778f41094e3cda277c4191e950b0616084f31d890b062098ed2856b0ad42798ec2856b104c768429f853e13cc75f429f88263b3214bc297053e13c46f2429f89ee37ca14bc4f51c010a5614a829709e2378a14bc4f71be10a5627a8dfe851f0a3c14a84f11bc10a5627b8dee851f13d46fe428d851a0a3c2788dde851f13dc6f6428d89ea37ea115c22b051a14cc6d5428d89f636e213fc2c104fe14cc6d4427f89f636da138c2b504e214cc6d3427189f636d2136c29f04da14cc6d2426d89f636ca133c267052e0874661828e84cf084c676422384460a54146827f1981088e1098cea842309c4277822304da084413384fe88af17fc01b8ae088533aac2148ea88813102422b8ae289a312ec02781d30c1e134228ace7f1d0212b4298407383ba01ec03944cf89be283c2938aea89832a1428a445983ba133a20dc1db09a10a9e5788a31145e116426042a183be106a000c001054e11a4150438d83ba01f41b380728233077c0a7812f02310026004838c8b8f07741fe440188022b8a2e2c3d516b20f5a273c1dd013a0d9c0d884e687a7018403783d28b870f6459283d2868b0d1457745c18f322b922dfc79f15c912de25b8af08b7b206457345bb90362b9a2dcc81715cd16de00388a08b6b1e6c57245b38f3a2b921c9c39315d916c600088ae8b5b23f457540cb81962b822d5c6b315c1168e3588ae08b3f2514576459b80020a822ccc94715d9))) (q (ReplayFast.packedGroup 6 0x2a0c2bc4819922e2a243e586d2902f245c57947138e26161a344c60d0d1120562c18af290271e9c2da42079522081a408cae301c62c540724429885217ca406ce051c1918561ac87ef15f90146028861515c9033e5708081019d201e74488058ed63a7420948039a2a112c68b41a59a2a069468b40e195c6012c0704801877e39aa3ffc06b00e207f23fdc06700da07f235bc7a70d6d1fde442885881f3007c00e8c99192e043407c8ae10e3a2b8a38bcee51dde3c2c30084ff040a1b9c20785d30e2e13ca3faca8f040d1fbe717835d1c610d667188e2f06b22ba2184ce2f06122ba230bce2f16c638c214fc617053d1fae34e83548b27184c2c946f788422bb2079c0f30dee2b822dec5bb172a16f2320c7c90cc619023f3c215140d0bbe1778ae88217056c082810b08e51f7e05d81d480d307e403481fe8be32b9c6a785431ab235ba1a4cae118de17c2190ce2f1c620514190834903aa0bc404985c4819300a406447d780de17123e7ca9f15cd002644c80088a7b35946b3853d106a2bfa3ddc0330f751f3601983168f7f35d46a78d588f7b2bac1998b5506611eee2c581ce8e8b18443a287b58bf6085a3d5c6b30cfe076226cc4d915f91e7e3a2841a8e7b359439e8d668f3b02742c6479b8ed23bca3cccb4f072d136e26d8af084bb0974574479795da0e6c58e8394811b0abc0ea40898112023228cc519000607523cac00307de07523c8c12f096d1e2e08f81f88f132ba457782b101791e1e572818f162a0642066cae1006a10cc066478580a6009c0c74783806a075214cc0ef05311e060428396847f08fc03080de86fb05440dc837c8efb386471d8e050b991b7657180eb012e038a337c0c700ce0322314cae5110219ba0c6c363054a18a40c644838dba120a050c1f9014207f23bdcae905560c7a3bcc13504f50a1630982848eef03bc0788afc8c7704942c84481911218ea028c05109022baa3bacefd0bee13fc1028f091e3a13cc2e9840f157e1b9a394c06d00ce07da2f8c20904fa1b5c641439195da17c41c8465395da021c394856b0be32d941c945d783e207622a4c33516c113be12e8ae8884b2bb4212859e885310a42f8429f8ca610a414f427984f213ba209c429082513d62a485d684db196c27a42118a92196c108826d1c490a3e32d828e890f152410884871b090a5632d82948bbb196c2ee421d8a92087210dc54904350a362a4865b04220a322e7c2110a92196c2e745338a92084429944198a92084420c429d8422152432d829d1c95084e10885490425129e2a48211094d1dc61088549090e35fa149c54904220a4a145c54904220a2a13ec549042209f2104c549042208221fec54904220ff46ad429180160a4227fc27909fd0e3e13c838e8bab09e42ea44f384f213ca2fac6530be917ce32985f2856b10a415a42c188523a9c160476b8ca63b7a3b4c6531dc11d7e346868f03a51d66346868f04491d560e78245058a0f3a39cc8610e711d2e0a78153039d1d2657084270d291cfe57781d508e60ab424e46898d121d7410b473d907a20e40ec473b95c6114c071823f013a011c0e744638e12118c57e473991121d6c42c42c985922bc239bc91d123e074a1edcaed06c20bc41ed43559c5e0d54718473595c2109c399c033018d1cc6574803306310fc66b282391acd0fa61f483f115f91cbe5708269019d1cb65748341006a0c72395c2e905da073a394caed010e15ac1c8472795e61f6c54f857c8c7f18fc3ed8ae68c6b2af431a471f95da108c1ed471d99321b9464b422395da395c10f82228e33048c38d82008e2f3c7c77e8f048e1b3c4428c8f128e1708442a4828b08620a4c2aa8d048e130cf419f8afc8e0f0b3415e83368e0b2b840648b1b01991c0e1a18e230e03380c706433588460cd237fce391c760d0c70185cc8ddf08142e9840f0dcd1bb62d785a509551b2609b812b06fe2bcc2d2455f89ba2bc2005c54919e6157c00546539daa11fc76b45499976048c65e42798a922bac5788f3f0ca61b22108c21108ae09e232dc65b15d110a62148ae88dd310d457046e79efa08822afc21d0435017e030805f019514a60b0815f0abd086610c8af08a33276c4ec81d8886f14a428c8a0a885f10bc21b8afc8dbf05540ab8a088db7020c08881d48db314a428c8a108b870afc1ef85c28daf32640798c968dab0b1c22283d88da72bcc54f85828c132a7c2c483d8884b2e24212417b95c60764304817a82bb2bac5728a2f0c2608540ae46d195c61b7432c8570807700c401d858a8d9f197c2e346cd953a19f2364ca2f15c91b1e22e8aee8d87117425d83c285ab2b84370886b05a90aa615486c28d8b2bac51786130b591b0e161859a886b1b0c21a8ae88d87262c576438595c619941c2435786ae2b9203ac09300e91b062b983228d7b2b943d187230b7d095e57287a30e46095a35dc34903a91ae654d867c8d6f1e8c0ec466f8f4a17021adc35b0cdd05fe1e0845082d705fc0b5855a834734540d18d168d6b2bc409484cb06551ace6b288311acd1ac62aa8d0509c9088e72f8e731d11083632f852e8413083410482228d4f0bb417484c68d4b38e434fce0d1c451a7668a87b91a2d1a6e38a869990de096a1e9c0cb018e0f4c01e81d48d2f3c444ed8f128d2b032c01e80c681072bb404183e307b50fd673f83f51d01) (q (ReplayFast.packedGroup 6 0x1c543bf465790fa224432b46598eee039a0aec40915d62b8c57282150c26223c20084af0cb2013c0ae46a59c362bac5748e0506861a920dbc1b70d891c4e3ab87250e25240e331887a8dff0fd40ea83ef9cfe0fbc74046d19c362bac7078e230dfd05ee368817a8f2b39fc74083f50f2a1182321c6430d9d078e6b282391acd07660f181d8807300c401c49019cfe0fac74048d995ca184c25748d792160762443c21f1ca91dd641188210cce24240ec45d38ba6103a310c04f0c411b9e46c86e68e2f236438b470b91b21dd232dc8d718b61c2a2e8c8870ba1084646b8c5b0cb60842243cc5b11ae121a2f3c8870bcd105644384148b9f316c46b85ce8a67316c46b85328833316c46b84188427316c10944a798b6235c253477198b6235c3b8429398b6235c149428b98b60a2a104cc5b041110c646b843087fb235c62d83fc8523235c148400b91ae002c69b8d4c840b2364102440f91b2103a47fc8871c9d23f646b8d3491f7235c69948f9910e3942049c09300ee1632434c4a50ab215d22b8c42b0ae100e601c858a8ddf183443446519042194214ec9970d890a3646b888718b60a342e888db0539175646c85d50ddd23de25288ed072123ce0038afc91e335c469d853090cb23b443248ef94361d4450448ed9506021c57648eb84622bf2474cae50c2628bc2e045c98b9209c2473caf3150a20da472c11f1149238644287c50c6100a6014805703251f7e03780590fbd236e70c86171c3523665788f650b123d9a3dfcd5f0f7d213e09a8589097d18b6316884f041508e611c823503a9235e69481b51a55128e2518b2f093d235621386f691a716bc2d2857891a31e6c78447cd88661f32467c5cb04d9233615884988f2310cc46646f39932325c37a86f315fd1bde226841686930ddc48b86f7082d09f662d827d069111ee39c8e26845f0b34117870884fb09f4104871d19090c6e578847b058e1e4201ec03d00b20c6a466caed0562194a465caef055a140459784a28baf0fbc4bf85d691871a0c1bf8ae6811b023417888c303a923261f180970b89230e23982de896338bc2588e30918309c46b78d8289b338bc26c8e3086c70d8c0e740a7814e075245ec8bd0af922fe111880487370bc42e183d5012e0752035c39300d60e6a138c65b04e109b632d826c84ff196c13f45db8cb6176a115c65b04550a3632d828c8b9f196c2e7429d8cb60a7245ecb9d0af122ee09a84b88baf175c0ea42b98572166a45cc43315d922de022858a8fcf28bc3f3406587b201941e748b58af616242bf48b395c6012c33448b18d16218442c48af826e04c4572861310d11c4e4d68712915b027403948ab95de048426584a08dcf397c73c85ef085217dc27f82050dce103c2e984f31e3a3c243cd882d1d1a187c454c53f1cd51a066b987bf0a861a02453c3f508c2000c23948a58ad607e2432c4a5150a07e22afc4db0abe075222ec45d137211fc24d481395ca182c40947c19a2a1f0468b46bb9c5e244c71845198abe14620a2ce2f1c62051435d485b90b6219457f48a38c161e9c2e048a1800a076244fc7d10901146626d85188ff71fec067489d8102034244dc09b0a69226605284a28e2304ac09887410e221c9433947d5826a0bd2199caeb066e2c5c19947d38fa61f540e9458f8e2a20843d1858e912f2bac292804b0659224e570826915c203ac06744eb8a4e13ac507488d86ee15f2445c45d14362bba32dcd9104de363a10dc65b04362224686421b8436348a444cd151a2e341459d8d02910f391c1bb8e448a4f149c57846738c4619ca378c4a515060e5a375c6eb0de2076229bc4a50a6e15fa337cae104d219ba440c8c70c1e074a348c6910d26074a43dc6430acd21de5088b99140d089e5718449044d21c657882190a4a0b1c436cb7309710156574842105620152435cf1d1cee3c24746882d0f3521a6572821508b518be55e88850d1618ba433c68b10b10c367448e8b0a7e39ac3014051861a0ce2026c051009a2b8a370cae310fe1b842b0441b825a106a3a2c04f0e892176090849890a72b8c4cb8384909f06640d082f0883712ec20d47b39aca08d46b347b195da0e64590839a8ed32a0c2fa46559436195214dc29b1aba353a2facaf30aea2e7c2bc45f38d221a4c1124119823e046229dcae3048a112405a853a85830b042fa428f858217ca138c271051d196e10d8d248beb1da42fa44138ed23bd214bc4131d0a3a7a14ac2950cb60a5c70b476b852a384a39cc2951c21104e209876a856b3a8c15a467b843e2bb423087b30f621452293c52715d628d433d426f84de21dc57044ef826e26cc02784ef0b611b0e345873886d3141436142a985e60da4154456d95da15ac2b64009945a0022426caf1145e2bac1638527096d211e22282e3082d2116282845d0ea2137a310c9230c41210e570842305b11e7e306879e89b3242c25889130bad06167888f13030a136235cc9950d7113862348371058a138218cc31915d1098e12e826289e313d427843d7888a0b1c1eb45838b062bca420c01d002e0bc240ecaef08ba207241fc50b0a122bf241ecaef150606f241dca890aed20e654f8576906f1f442ba483595062bca417c8830fb615ba416cea1056920a60a988278092162a412c26b04ca2bf240fc2250af9207626284a290332064579481b9352) (ReplayFast.packedGroup 6 0x1ba657180eb124109b66a8826c885b01140e741a3885a1ba20cdcd151a2e155457281a303351b2e05186cb01bd1e1e048809f0f0d28163ed857c94070bc43cb45d58b3a168457e436b86d62232218cefd0baa2bc2138c27d09ea34344bc84e5086223c469d82711a9d280600b80190036143a4ffc7b3021914d623982bd0a69226609084cb0939126e5798a830935188e23984a28937188c2ba433191ae180a196c899093502ce19880b3065927f644287db10cd27e6213884693e70cec4f949f7882a17a23b8ca210ee108be19d8341045d27d615e833b06710a0e1398282845f277c11749f385760cda4f7c6b70f4127b6097824490cf218c43349eb8c5e2b8241ccaf30fb620e20cdc19b03a9010e021833093d3235c73049e795de279650d89a908e120ee57987d11075206e40d8af293c7075416689e180860ce204dc09b01521e1a4efc237046607524eeccf30af51aee35d81d48d6304840ea457b89e225e4358887286372bc42bd831a93b72bc409484cb097d1ef602183410f791aee090845e833b065c0ce81d48b4f169c55e8af28bc3386457585e50bc238bc71886bb1c4e242c39c87ab13af35bc13f49d59062228411c49d385de082413e8c8318da1124249841688fb11f40e744d79046135a4e8c47f140d246639c8918939f08b40a6485795c60a043e3485590aa215c503490784fa241a110ce731c1e08824e6c6650b75272e2b587f4939338f42f342fd919e150c300418386fe060c17e49bf8c0214cc2a188ce920f13c44bc445d88ba281a479c95912b616b23bac9070ee90fce74083f311e526e621388469357231c14e49a7848a1e7231ac75b157a18d44308759138d267e5758e1b0686267a2a4c4490a9101de03b81ce8ebb28441e1875d044908867118952840b0814110496b812e03922e4c5c9135609c215ace8905690c3618682b48d671acc274495d8ed6389a3d7ce8b0569001e0038afe81b332642278c968187030c06c45f18be2251a3d6c7ad0f5e2bfa495c20909c9246671389039c7a23ea458c9b91cbd043e64c810f192d1cf63e288b08c3325c447f86bb0b9a1cf4467438f95c6184c447885284f33bc47828f1f09e60e3c102822112ba09e478c8f1b07463b9430c48f98072073a475ce791d191c5e01f8472881f3c6420746019a76353c136422f845e08b4384423b9aca359c11d88ea8a333c4428c8f128bab104c38b8f0907463c7430085d48e23181c2e0431b8026003c18d46cf8266049c367462f90c618ba2edc1370fba1c4208cc46b035e046214ac5db052908ae11582948bbb176c2ee426784561772102c20504cd179e47c85e691fb23e473248fb91f2398a10dc21b11f909fe6c4827e90e7348447d45898b122bc23fac42312d505ee0bd8ae28f9b26fc57947c792562b8a3bbc91912051d1609587448e271f34574429d853a2baa20dc127083513be09984ee831b0634576420790e6081a2cdc7c70e2513ae44584ea855311a4154432b86562bc2186c30d04450ade571877701c5043664c8c97134e0432047c2b70b3501de04780768ee326243fa426d8ee209b2103c989040d271e44187c510b127166b785c893870dac4a74487824607e2138c48704e1270621884f6937f2ad453f857891e72404479851491ff38ec47f49bd95e608944d749bb88fe119c4d749b99c1a267a06cc0d915f926de579898b0be926c61b0894f8842105a352c6a5129d057632f815c92770b1c49d48af95ca223c457440195c6223c200496f80e20f4207ecc9901fa325a2a8cc99192e25bc086440f871e09e4102855104ce103c110487b90f6074a4d7caf3157a20da4d6c5af0b4a15d45448af29357150c6a845cb8b9609b24d3c0050dd5173e27485ce934b112420b49a39c32388a4d0c4131e11243e717890f1c61172e4af85ca91af38145748aeb1c360d0c48a477d9c5e38c435d88d68c2f23fc30b877c933f388c4b84999808a091232cc65915c522be39288ae92c711244b149959cfe3a041f5c3eb07e62bf2084c1090215264644584a2931726cc1bf8643044926063bc845a92f7361c13f455f810a154a215cf110abe3c4a0bdc17b090610aa4bccd1f11f525de5058bad140d11f6395847c92eb0cec3bd476995e626a43b4497389ba1e5440349719c7223fa4b7c1f10dd525b6272843092d7021c2a949699cbe39ca4b3c33b05bd258e04e83ce92c310c46a2445d88ba282a4afc4310a61175e73f8e8107ea175a4aec551081d255e7078e228baf26142eb495586c2105a4a9ce39129f23fc72f46d18da223fa4a6caeb05760cec193494b83c600143d548f19a8a353c2f88d5911e125267398806928f360c138494583aa0b3416f4943886235146ac407780ee16324a0cc6d15c22b8c641871d0a65175627985d4927b15a457e493b80ca0b32498c6a511fd129e253826c9257027406f48a395ca220c12b488791462b92186ce611ce60c344438e889243025c40846918d22074c3078216805f00cc01745d18066162a2e7c5cf051a174448dc3431c0524562e685d08f931f1c3e481d2862f2ba42138316906f2bcc544883692270894255489f957a227a367c37f0d9d244608f8590921b29ec40a42b39c5e0acc7184909920a074a317c7db0c5d24160ed84d091231f742c3c7250b0d128e2518aee8e8b049c3a247a38f46)))) (q (q (ReplayFast.packedGroup 6 0xddc13e8c6d0d5e1dbc68b8ae912f2109c68684170b5e1b3c68242f393a612a4224837708f2247c48e83770b5e12ec5048225136a2bc40ed811909a22bac50882f3134e19e223cc41708f22ba2254caef095216ba4d3c4c700e51a2610e857b0412320c2d48a75089209f4636833509ce0bbc2d784a915de2ba457881190e5512a650d89a9095229dc6828a6c8ce71a2433945078b5229f42bd8209190609f4636821d04de141c4318a75062a1d2c0a7807b134d1d9e54f89cc8d9f0bbc34482250a9e2ba2283c767049e16bc53e857b04fa31b43568209190608742638ae703b61b3c1128a7515020bbc17c850710ed2a06022858b00662ba23b3c5af14fa15ec1048c8304fa31b4356821d15ca3414686897915ce345c26386cf0ede1d9c57881db044a282426f82ef112d29f653e8ae8921b2a644864a7d8af609f4636842705d229f42bd82090892320a53ec371082d29e63b48aec913b03ac44e4a778ede1d9c5044a7595ca340c2aa8a6a94e328644bd47178d5a159a2d6cae314e216b406f46dd95c6132426582d30892039c36e871694e70d843ccc2f10f3207524b6c96d0a61178e09a851b08b5177e2ef85e311b6389a142c28515c5139613e84e494e3012c22680de94df03ac04b80e89407008400d8a0315d929b668b8a6b9a1a25e23cbcaed04161e5a31dc46b0c7506ee44181ba8def19e437b486795d6007c01088668557008400d82aa94d3170440485b494bf2bcc55e8a0486372bc4292831a94af35746b94a0781fa252a2c7c7230b1d23de54188f692cf18e44fe41d98f820762477cabd11dd2266222889890cf111405347078fb615fa1c9c4a511da0e4a155c2f10556259a0ffcabd15e500ae034802b03fd010e57582cd0a4a010c383414595d6386c0a285e48f270134293879304511f4e52b8af2891f122424781f8814f2bac17180a68a6f162429b47918ea2219a339c225140d18ee08e863a863b222c2828a0e80a7014c18e4645936a08941bd86448aaf12942ab85bc85472bb41b08110811f0a8c04742b985460ae2327c4a50d051866327858686fb388c4b886191c610a863c88aec8347048c1a541478b52051c48e891f135219542d74151825e0caa0a3c91d123e16a425d8a1b13520ddc17781a314be1f4c26f8151028e2bac574844514d1068e2d782ef123a247c2d484bb143626a41bb871b09be2bac222841703462b9c1508ae10d321ff437642a186ee111420b842715d1068e0d1891d123e12ec4d4871b054219cc1be814715d2109c2d54a69882e109c0d185aa904f00cc4134a679c0a11ea0ecc69d03b2066a531cae30c26265c44786650ab51fde3ed87f694af26a452b4a61889226c252dcaed08460f6a519c08714650d961b2857489372bcc48e849a844f2b8c04e822694af2a142de4a51894a155c41c4a4f844a2bca526c03f01cd225e5758453058e225a524caef0e36286c0de47078e0e0752485caed06c227522a0c1b50a8118664b88619121638ba523c269098e09822a0c5410af9291604381f910ca15742bc4a43826a14ba488c637122128e601d81ce94532bcc39b883692db09f44b64a0d95de22ac5a88874931b19fc573478781361e1c24c48f1843633cc10e438b95c22ba4213898c87130e2c1c445c98b9209c223ec24508f91e063c08ae2869f0d3c50640bb81762ba233bc1310ced0a4e14988f0904f004441349f3852628a24d3c00d134d1b0e3e886c293ab28e4576489993e62baa43ac89915dd1ef63de8aea84f309e4578473d910a1cf22decaf30afe2eac2ba42e18b7a2b9a000c2e100011b2e14386ca8ee321d43b84833906627522c9c59315d51e6604287989483006c00b819a947f008400e819a89a71d1c26948cd95da0aac1ef87b08983129454484c115da2dcc4664a3d857e09ea51dc7470785288e4d488e6821304245764a05940a2bca509c12103fd24ee575893b058e0cda3ffc527141d029e16684868057064401580a6890f2bac1938b19066d0e2612e8389090e11c2361cabd0d851e062268a128adb2bb4043856d07261dee57789a91445085e46f821681772bb4155877b01761ec2152caed056215b2085c7ff08e9042615283928207042c084810308e51c86576842300fa0e4a33bc7210ced0ffe576856507fe1e02015c191005608a251cc08507c60e5a37bc4230ded10c62188af2946f01f43ce406f95d61494025806f112d28d639a81ce91df26a4477443190722ebc39342c39ea210c2000c2c3000117be73c85ef085217dc27f82050ba613cc78e8f090f3620b410f8e8c944712942ae857e8d8f288c363496d9a062b94679855512d9226e44d84b6946706cc2ae80a08f4721bc3d146b3937e1acc4674a31874e39fa221cae301e2110c071453595e214d40ea42ff95de075415682fe945323c44a34a2187e2066a50fce8b100925ae0ea82cd057a0cca2d6c04d0b590f5657180eb12d50cbe04e858c817b01ac05e406f96b60cba030c06f00c20f52413c74b104d1e665768799072928666a18ae71abe1a0250ac01d002e025c17883d4873b0ac41ce4a1395c6073c023823e94232bac1638445112e027433c4a0d809e1a424c1c445058e0192490c2e315d123c613e84f51a1a25e447848b3943628221f5cae3089a22ca003c97d07d6260c00343f387e639fa2e4c4190b91) (q (ReplayFast.packedGroup 6 0x27d630b8ae893d714fc7358e7292f325f469d8a1892233834488493d8c7611540ea48a38e86228a482c8c709dd236e272895f119e3864575891501e60a32461ce0f09f50d9e0cd896086c70d9c1b148898a4a2a82315c62b15e521ce292804b089a27d23bec77d15d20d0c57544b189622ba2412c9c9067a179a389cae903aa0b3418cc42706311b9e15882ed0e2517be57781cf0c6e047c281452d9c0a38345748e9515d6386c498844d1c4623f472f852d1ea217ba369c5550d8324ac4af45ef9dfa17bc373467583b2257a31fc90311f60cf646d8e22832b0b9c0e740f795d20cec48240f58aaa2582074c5631279035657180ed149903162fa8ae6806300c457840af809e21da02bc2e315d100c61b08aed00622bbc1b98af313522a0c1bb837315ce16bc2fa403180ae149416383750096114c206833910e204a4018405780ae0dc41ba80f50e960a0429282c706c22bb402584530b1216042b983bb01d21bb420681b506720c540628825067e2ba202bc52508fe1ad419e887100960a0422983bb01d20ef42c0847f0a4a0dc41ba874b058e065425e80d5015e015c23980f70b390cf629282c706ea012c229812f006219e419c40f58a4a0b1c1b08aed06e60ddc025845301ea0a0419e8af3157a1da4573433d95de0cf431f80f506e60ddc19e837315e60d84576837706ea0dc423f821907762b9c1f5898b03b604640e7463f88fe2b8435a84bd10e213241dd8674867b2bcc55e863f10e103d61ba812f0cf20b1c025852508a60ce4097824515ce04a41b98af3050220a457482cd006627ac11f40318b5e04bc1228679105200c414081db06e62bcc1bb8ae70a4a0b1c02584530da60a040258453094a16842ce8ae9059a0cfc19e822f012e03a43ef80f50baa056c36046d38bea11fc11289b30fc2230c29a86d3012e0f443ef80e884fb09f44bc887311121392373ce5515da3bf43734aab92be2712372cae3018e034434586e50ae12aa61668319806a0c62553c2f1072d2a96467819b12bd02ce02480b29547270447884a095432b94025828103112a5e679821c952b33cc2724a9399e60822548c2ef082d2a3e22282e313612a36679853091332bac17188988db72bb41b086da8eeb13944af425980960962328c7750ca10b96316819105ca04a401f82f08943353c4af43db95ce220c297411195da0d841ed811100ce075224ec4a116a21272545cd5913ad0826104897910e622244954a8799e624aa540c9c314e9241e6798555120d273667984f0933f0a444cf49758cb61e6414d897d139923ee71f88fa91fb38fc47e45e79c7e179a3b5ce3d11f9177e3b585de928f1dac71447398e72177a488c7391c5109fe6b8827e91e335c44a3481391e2351a3e4c8f11a91002e478800a8437086c6a347998436352232dc21b001513de32d84f68a63196c29844f18cb6351213ec27d09e113d613e84f48413082427841c9899e07223a0c79915d9190e4098af28b931f24321401380262442260c4c115dd0a4e14985c88d5f1d0435746cf8d9e2b92486c90d15e5178e09785e287272a0c1c9482792ea2ba224dc13309350b9e17388268cef04dc33b4a3786ce28da511ca2315e515c62b88ae2917b22f457947d986ea1e720e3c91f038d0aae15d82aa8c4b197c3ec86248a8311fc2a04a7d8dca034253bc737135929c655e85f30fed29b6702841894472af451149dd95d60b8c1204641924a19024cfc29b133d27661bb89b8913f17cc44f49cd92f608aa4cfca710455140623f89a90a011a065308aec883323c400589cd15ce34ec20c82670bba35ec6a78681133d27366a3829b04ce17746bd8a1915ce169457989cd0c5e321410489dc8837237c20d49d38066054c45bc2ed116d2736637827d13b9270e10484f493572bb416781ca933f1d442d389dd041209f4642873d18dd1f1655e89a90a55106e307841a83772af442f87c503761d443ac868d131f1abc286497d95ce353c2a18a56920b0ab416848ff8c5e31ba45cc37b0e4d1a066a48d5d0d0121e63a185a515e626f411286af0e6d10666a78ae70016176414d85431a76351a136c41904d914b617189c285130a244c741c590f2071217ecaef15d20ddc48b852d017909b617e826c910f2ba415887128a7303e407e853909d102ae055845e885b0bbc5308ae8882310b436541ab95da0d8446641a9835206ac208431386260c4425144db9e223c4c4ec84db03b1185e4cf861712e1216e04388a482cb059c0b280de80ef091403b406195c6025c03088108c87074c38786188b9b25c447f88db0b9916de46782a594821f044a541cb95da10cc1524109917204220e4c4df14120bbc12041c78fc2190a0e2c1cb0392071c0e287a510b616da21ccaed00fe10e2418c409082d1cce5708087086609a43994813953e0dfc2be47cf8f9e12aa367c887172a204a079cc99192e03e407984d881c72b8c22480e28d5f1c9417d46ad85de105a355c83115cd1a2673f897d1d0103de04b83e901d20f4407b857315f915ee70d8aeb0bbe179448d87388a0f0b8c57442f399e60bca120caeb088a090223cc9b308f112a602789aa85e70bcc57985a488f308944da890485e7141c1bb857b0412320c13e8c6d0d5e1a8c35586ad043a29d42d4868915da0bcc10e857b0412320c283868915da247448f84bb0892) (ReplayFast.packedGroup 6 0x2b8c6428110855f13945178d0483930aec433415186e60ddc31340e18c6e19c206dc9710445027e3a88759055d017e24986ac806300c402f8a8f15d101be222833480af2bc4235815080632bc43a8805f15ce01bc3e88abd15da2a24018862f15c6111402580570c621b2c5748459155a0abc04f81c880632bb454487d1157a036c5768a8915e21d4442f8ae70fa22af401888e114e21a4c45a88710faa29da018cae115c600c44dc8ae881b72bbc4d481470b4a15d202bcabd15e21d443178ae30096036c5778031088a0b1c292875900ae23ec45a80e10672182443881290fbd0ae63ad89c6842f19e415c81ce83770dbc1b2411181e6129a02fcaeb15ce01bc55e805f0ea218bc3e281bb15c60a04088847f0eb20abc18d8aed085a2ba45788ae306c2112446481dd15de1384158874b042e11cc25186c7086e0cac097872b13610446573805f0c5e2bac0dd8ae305021f143a8806f0fa22af426f8ae90d8e027c576842d10ee149c5768aef05622b8c5788abd04aa085c088856b0f0d0c6e3a88759055e2af43e886310b4a116448f880b10750abe4da8225009e1ed2088c11115d9085e571803f0052039a088c5910221027e3a887d1157a027c34c870f0ee61694514868f042d027e55e87d111f61d4443087f90ffa216417a85a50d1e28a202fcaeb15c2017c3e28aef05422ba202fc09f15d62b9c157824715c22af43a8885f14e223843498a8904be2ba43e28aef15e21384213831b00be00cc1cd81df0b2d0e6e3e88a76855f2b9c570809f15d62af43a887d110be29c44708693151223ec12f8ae90f8a2bbc57884e1055e320c5368e0507463b9c74a8c6f09ea38642a18d4f1e4a39ac679827d0f3225f41cd86af0e1e0bd433b8d050ffa169449587f11ea217d432589351252136472a8e810bca10542f484290e161e6c4168e8d1cee240c23d847713ad165e4d381ce88ef3564278814b12c10e6e3e88a7686372b842138abd0fa22a2442f875114e223ec470869301160c6c38782f50ffa1fc218dc5a514510abe3e889d304a629dc0ef88ad039d097e1b983770be905264eb847a813f2ba412a8ae315c211243748ae715d61f141408af115de0e8c77380d514da31bc27a8c8515261e644be86d71c32150c6a78f251cd63a542d28f5119e613c46ac89d7013e2b8c5708aeb0f8a274c5778af109c2094c31d81cf00f61f6204fc6ff03aa12c415685e51c0a11ec4e485e908521c2c3cd882d1d1a39dc4e5809e823b2bbc57682b106c2138421386db0e4218dc0e7811d093903c67078e230c2d027e72a890280df027c0788abd0fa201bc3c8411186c211241cd40f195d22b841348ae1157a1d440268af101b62bbc1508255013e2bc455e804d0ea2217c5738a71039203c430988e10d7e28744428b850d9a183c3e88a8911f62a641268a77135a064c38782f5026a1ff43c987f110ee097c494892d11c61dfc2cb844a81e32bac29289dc81df2bc415f84c90971027e04f8ae3009a1f4455e8af10892217c3a880db15de03bc037828110ae18c40a48ae70eb22ba427085a50e9603ec576842d14c22154395812f0f2503be55e804d15e21d4406d8aef15c6112404f8ae107aa19a4140809d01ce035407780f10dba2ba4577842715e22ab43a8844906ee2af420b872b08ee04bc19585130baa09541298573127903ee39b84ab0e1e0bd43fe869881b7286c4d481c8813f2b8c02687d1157a2bc43a880db00de0a04318875908920724073885715ce286c3638aef15d22ab427085a503761d2c41b85750052064c57684a50982108404f811081b71d445788ae3009a1f4455e8ae1089219a404e828101ce0c6c57786dd055e2b8c0268ae105021f4457884490cd2027418d8aef0dba039c54486831376115422882d3076e04a435a86470a462ba421384170e56047424e80fb0cb2239c06d81690299239e570804d15c60a0407382d315e2094c31d42af95da0d8421182af05a6105c57482ef15de2bc4556872b08ee047435a83450d8e10da18dcabd0f8a26a418d88e68c9f09540c942af95da0abc2e1864f14051aae6b386ab1ac92ade010801f0961050e09c813b0ef905060a081430ef92ad600b801909612abe702868091432bcc3e88aae8f1b22840cd414b947e04320a4c14b02922162360ccf30d3a1b020c7c04d026a1e340c74ab38b9a397a557cabd0fa52a2e57482e306820c6202dc0f312e1014e02d8052909321240374a2392e223f24dec2251171212e4718aae815f089417d80ae8d03383431f452b92c2270228dc4fb0b9913f66a18a8a80df01bc4428ae680df146c2d28a2315e62ba45788ae3089201bc4d485a70a56051c27e86808a37146c4428ae68b2314dc28f451b8a361694579451b95d22b9c578804d0b222bbc270804d050e2b8c22487c715de169c02686cb1096169422c825304aa146c0ed89bd044a1cdc47d880905e916465778aed050e2b8c22487c714c20464395451b8c6e073c28d811f0b21225e4df897101f212c218dcaeb15e2225c18d86788c7f251c31f4ab1944a285c5054919868624621d4c3a90762037a037caeb058e01ba557c8f51c62386448c4aad95d60b1c229806e89db11fc276888b09bd141628286c70ea22822550c56b073903d66818ae51502084c07a48fb89561692381c9030e0623ea526cd3b1545))) (q (q (ReplayFast.packedGroup 6 0x1674139843b00e6056c1e2817e80b32bc4270805704d2046431181e904d2109c01a8319007601640e7807b01a107a60ea84730d6a2834090812903d2075c0a6817304c1188e08c8269084e0bb4353872b062a077403d8ae309a2031c3a48307060a188a2e4cc6f0a47071c23c435b8bee397c27f88eb0c89023615f808c85070a0c2d2835b15ce2bcc54489b90b5e097a1adca8f15d90a0e2d28af305422a2457883a31dfa015c2d48f251d2a16bc7028e1915d6109c5368cf3043a35ec57387cb0bea206412f857f028e247c48e8e6b153a2a6477384bb09be1b1c50e8a1706b616bc02b85a915d60a842d28af315122b9c2fa891d123e12ec26f86c70dce12dc0a3825f15e21384213805f0b3a15ac0438aa1148e2074141435b9caa090c3cc897d12f619dc23d84150b4216741ad85270a2621dc1f982ef11be17a44d280fb08522b8c6418c6f0bee1bcc08e84ff0f0d0d6e2ce85a115e20e8c77e85a91e4a3a542d28af30d6a0d6c13487cb1c62050c48784b105660d5432882dd01021c543db869904a21dfa1adc9030bda10a42fb84ff040a16b42798f1d11a220b433083f30dfe13141ad424395e62a242fa87cb19e609f41048c6f00fa3212041caed06c2020a0aaca9b001103363ad81ce815f03c4574405f8b4a2bcc0aa8157029e054c574805f15de26a450d824513722bac26f85ae80bf16945798ae902a6053c122842713722bac02f89a915e213843a581dd049e090c2d0859d00ea01ec03987d915c611e417b80c70d2a040c0578af10d6a04a4506812102d207a40a640af83aa115415f82ad11960ec418782de80bf2ba402b814f02a609144dc8e1915d6109c74a85a515e6148c5448a6d1c0a0554792815719e608746bd8af11dfa0e8c270874b03ba017c72a8ae71a9e1f2c40c8e6b0b5e23ec26f85f5116a2a6454e8a1b143a285c48e84551dce02bc17788df134a172407d824f15c6320c6828c6f00ea1bcc104811d03361e643df85f11ab214cc4bd8e0d155e17841be847b104a1a4a057c5a515e6054c2918af115d213843a58ae70f962a240aa814f0b5e22d422a85f5048a26e457588770a4e1ad4134807b098e1f6403a8ae303aa1d2403ec41b01f5017e5748af109c21d2c0ee814f02a609144dc8aeb0b4a2bcc2918a8902ae055403e8ae70f961eec2d788b50f6a2e9c46f805f015e03ec127859d026a01d41c683c101991ed60aa815715d2053c0a9824513722bac2d28af30a462bc4270874b00fa1eec0a385af09be1b1c25b842710ee149c35a82691396128c01a85a10b3a1ed23ddcae715e61f2c4d64787840a17c43c385ac8f6b040c06845238a460a8457445238b4a2bcc5778a1b13522ba4576815702aa2a3c57584df0b5d12de12e82b115de1c6c54289e4819b2bc425b827b0a4611cc08180cc8cf717a433d47ad8cc21916102882d0c891e6e2d682048f271e7c637479199e624ac2728c850f2231ba1fbcd151a2e06940cd819f07ed1e4616584788f1b353c573889701e1103e4688f1d09e617ac40384291dde104c782840e8b2f0a042cb478789e62abc43547838e0a033c3c1442f95da082c21783988eb71cac3dd474f99e609f2385cf2509e51be643f889515fd1b761db84508db7203419e43fb901a20921fbc3f707f62bf2366ce5512a519ee214867a8d97087c338c5eb11d60a3c338465b8bee196a32cc4ff0cb11afe739814312a51a7667982088c8b234432246939cbe19d233dc6610ce119de70287388ceb17b473984290bb219c62fb882d0cb713fc4688659840a191678e85f989e616b214bce89052d104e20985f88c3f104c78546198f3617e2304ce791d1d17b673b85ec8bb339dc74745d38cb61762148c2910bb10a6e32d829a8017002c14d45bb85220a6a27fcf5109fd16b67a885d28acf02242b3449d95de132c24e8091097d155e4448ae486330c6457444f785c621ca098c131026e1862009c00f0025130654284c087fb04741fe44f18d1e18220e4c1c915d5126e4518ae486d7127457742fd823a13da173c12d0935077e00682e6823b09f427840d589da126202bc0310b4a2b9c02b8af3153e1f4433288850b76035440c8aed15e62a7c55e87d106de0dac08e88390be61d8c3f487f681ab20645768abd0c3e2bbc57880d50552217c3a888e115d229c434982b10aae22e439081df0329047640c8aed15e62a7c55e87d106de0dac41c85f30fda191206acaf100ae00c42d28ae70c3e2bac40c8aed15de2ba4158842315e62a7c55e87d110be1d444708a710d2622343938557108a22e439081df0e560bf4443863680af2ba45788ae300621694573881915da108c5798abd0c3e2bbc1b0808308922694270842d05da0a0412a82530dba035451b811d0c6e073c5288057127a256c4ac8527079a16b2325c075039d18ee20a85ea8c3f00c445085a48c2f0b8c4a7460f92e203cc2984031806216a2141c3e107ba0a0a0a8c15115d918263a787b48b2f114c0258a6e822325c4088861684b3027412c4223900a03c41114591810e296a10cc12f043111de33a88ce81b7201455a80da806300c423b44938d3a1f043c644379cd610da23bcaf30b4910de30f833d1ced0e6e73585ed0bd239dc10f83739caa1a0219ec76b067a23f215dc4ad0d120aea1b2cc990df2325a18dc42713490aee3d6867a8223) (ReplayFast.packedGroup 6 0x19c2207cae5145e1d1c367406b8b5e01ac5758ae50b5228bc4d4839c855726a41ce406b8b5216bc5728aeb145e01ac570874705562b9c0e388af0a6d0aae70c8d3b18da075c6a18ae50aaa35ec6818cf309ca2a8c2d48e051c1a388c22e8e5509ea086c50c897b155e2ba403585af1e4a3b9c577899f0cee10545718c850906397c74a85a515e20e8c15586051dfa103a29bc4790a190b0e3028609105a14dc29f85eb100e0b0a29bce6b0736180c2148a1f08273bbc20942c388520b0a207c609105a19d4454840e89f30d9450344839c32120c575445d8b5211744d48ae515d628bc2d7839c88bb2bc477e85a51d2a16a42d78d7b08ba340c6368ae115c61c74641821315de0e8c7738f2509ea34ec10d81d7133e28644bd86771c322bac6a18ae50aaa2a8c574895d07f633cc13680f10db6020c1c78ae689d3262c0e388af0a1911762d485af15d62bbc5728a2f0e8e1174574448381e225c4079826c88bb0ac42b584e7085a2984121845c855731b42728d4f1a76257c5738e1915c2236c355867f0efa245409ec6b3027a0aaa14fc2250c8509e6330882d0582180c14f8e73100e3bc430f8efd06f209e2235cd3b09b61c344af898d119d01ae0358af30b4910e60788971119e050c0a087aa8827187c201c4130cb10e7650d8747141d01ae57285a915d628bc0358a1b0e8e26a450785ae82bb2b8c5728aeb145e0574200438d9c0a0a321bccefd0bfd0d9e2748530868f0e8c578406b80d616945794243823e1caa035c06b04862bac5728ae10b521d0c3f187e51742214428687450449090e57885a50b5216bc5748e951cae31b427a8d3b0436075c50c8d7b12f6350c57285551a0633cc2728aa3133e19dc20a806b1c322bac5728e051c1a388c72b8aaf0e8e15547928aef15da0ac42b58d0318da2b8457387e10fba143423f8479048621d4642878d1cbd090e7738aef15e23bf41d1824280d701ac2d28af280d72bac57085a900d6169c57380bb95ca1d1c5178883105e1a343ac850d080604c4392834680d72bc463684f51a76086c0eb8a191af625ec2d4829b15ca38142ee855515d2350c6818ae119e613945518aef074616bc7928ee71d2a169405d8ae70e8e2bac5178aed00d60e3c445842d141502ee77e815e80d72bb42108aef056215ac5758a9f071e0d9c23f8b730a9e223424c805500d602ea1b3caef15da0ac421082dd0a06047c3958a60817702ec35842dd95da0db421c42ab9a76233c503826c84871b2c57641d789ea29d20afce5715da19dc0af408d811a075207dcaf3153e03ea0d4caf11dfa061432d417b8cf2111420b415f955e105404140fb922e15da066cf05040a3c7c2fc408b86a20b7a041ce6b043e19ea03ecaf3153e0dec45e4059955e1a4a02bc07d0b4a2bcc5778a850b5e016423f8ae70bea2ba402b8377137101f657385a515e601f4544805900ae16bc23f85f506ee26e4574407d8b4a2bcc57387cb15d22bb41b084230106015c2228af1058e01645b9846908d614942d7847f0b4a2bcc1718195055612dc4f18721025214dc438405f92ba0fea02bcae90b4a2bcc57387cb1c322bac2d78efd15e2016423f8cf3043a015c6bd8a6d00be2a2447d8243103217d474a8589153a2a643cc8e6b06ee051c48f891d12fa16a45778ee7097625ec792846b08d22dcc1d184df131e19dc50e8a171a0a381423d85a10b3a022c57585a515e62b9c3e5805908fe017c40c85af151217d448f891d097613b4578814715de2dcc234842706ee23ec2c484b70dce131c31b82690ad6021c1c6832f073a12641d78ae307be048403e83d28117395420a808b001a06c4039807b00ea0cbc0518ae3190624ac0af85ed085217dc27f82050b5a13cc78e88d1105a198473f868907e60ebc37c86670a2622ec1bc408b84d22bc402c85a515e616bc23f8a890bea051c577846908d6247c48e84bb0f96109c1bb88fb15322a7431b874b0e5603340ed89d30066105c0268a7701f62b8c382808b08121c3c17d8809101e1ff42ad87f10dea0b720afcaaf120617c455b836680bf016427c8aed0866169457984b715ce1f2c57585af08fe015c02f8aed0b4a10cc57984b70ca5017e577871b150a286c3158585037a279c26f81ad041e12ec0af816104d2021c0eb8261062a0a1c57185710352120c375872e80b32b9c328837700b226e4574405995d6016457785a515e619440a38aed0b5e2a144d487cb14361c6c2c2842313ce06b40de805f050e0a0457185a909be12ec0af8161035215c40bd86eb05b10e4625d84de80bf1694579805915de2a1438d8651028e2bb4211805713ce097402f826904c2075e576808703ae0e42328c5af00b22bbc2d28af313522a142fa8ae68c8b26a445946238ea61d3439b405980b22ba21adccf309ca24ac637852319090a0e2f5897108520d6a10cc5a90b5e21da02cc5a515e6109c1508a8900b211140ef82e315ce1f2c20b81e995e20ddc1228683043105fe57184490dd101661508ae7050607a42d282a115e62bac02b8283135226d44d9805f00b20ddc39b81db02fd01662d282a115ce2bcc3e58aeb15120a0c57889a9136a26cc02f868308aa01620f4c5a515e62bc427082690232020403a81db13a61cd411281c715c501d626381cf048a01d20bfcaf109c2109c08c8623148e131c20b81cf0b42)) (q (ReplayFast.packedGroup 6 0x104e2108954872b34ec679827d1a860bf4145838791820fc469d8aa311820db64c6849285472bb41b0856b13aa0a8c0ea436792e227d455b814103b218021adce73156a254a042caed0ad602141f18361072902ee4af80ba859f34ec64282091a86353c6ac8ae718da13d410d8a1915c62b844eb827f09f214c2002cd3b190a08246a18d5915c631b416788c111e200140f180fd0a61052611d8148863f34ec18f432d9a7608246a1828b05fa2a8c46081a504750c7e4e08658859f08246a18c6d15c2356446088f10d560d9a161c2cf154109662268616847b2bac1718487014e08bc509413d95c60a0412c406b80d6169457940bb990a2b8c6368ae1138a13e4138406b95c22b9403580bb027a16bc2d4841b0e8e0b0c11e8ae685872bb45478ae8847b2b945178613095e1cdc5728a2f09d104f65738ae50b5215545778af107463a5479285a50b5e01ac5748e0518da13d469d855f0436075c50c85dd0686386c2f280bb1a86340c7738ae10c5e35ec4bd847b13920b0c0358ae90686381463684f51a76157c10d81d71432177470d85e515c202ec2d4862f1af625ec23d89c915ca15545778af1074604f479285a50b5e350c6818ee70a7e3bf411e8931154633cc27242c39cd62a3c72a89031dfa19d472f8931154633cc272423d9d2a0d0c3b586711cbe2a3c72a413d80d62ba45478aec81772b842d4823d027a02ec573413d80d616a409e85a50b5e2ba41718ae308a639ac79283431c0a31b427a8d3b0abe086c0eb8a190bba3b9c5778d7b12f61ce457883a31a9e1b3c77e8e0d128e20941cd89b11caa1a0474a84290bee0cb427f86990f590a3657683610842105a11ecaef15d204f4571806b08a60a3417182c30b4a169c2d48e0518da13d469d855f0436075c50c85dd0686386c2f28e6b1e4a350c7738af11dfa3a544d88d4f074639543338d59082a11ec48185ed0cea10a472f85f7126213fc10285ad09e63c74468882d0cc219ec11e42c393622bb2146cae915c616a409e8ae50e8e16bc03582e315e20b1c1468a0115de0e8c2d28d7b08a63c946428e95136239540358ae90686386c7028c6d09ea34ec10d81d7143225ec23d89030abe17742f289c91cd6340c7738ae11a9e1b3c7068931086e397c4168e730586104c46b85d707de0d94109428d94022bbc57682b10ad61084273851f12160a8c43a850f08fe18dc2758490827b2b9409e8705122e2b842d286b115cd08f64b689c4827b2b9c57285a9051a01ac571844d15d20b8c11e8c8515e235ec2d785a5063e381463684f51a76157c10d81d7143217744bd87391e4a3bf42aa853f06da395420a8e9515de0e8c1a18d431a063b9c679835b1546383434086711cbe25c427d813d1a9d0db64d88ae8863f01ac2268ae905c626c4576428d80d62ba41a18e0518da13d469d855f0436075c50c85dd1af625ec39c8e1b08f627245718af10b523bf42d285af1e4a32146a18d0315ca155418f853f15ce3a540358ae90686381463684f51a76157c10d81d7143217744bd87391c3611ec4e48aef074632146a18d031dce33cc4958aa312621dac3388e61051a353a18fcaef07463b9c69d8aed1cae33cc4958aa30a5908f657285a9047a28bc2d7806b15c6113457482e30692169443b88dd11be190c573423d95ce1c3474a8ae315e22ba42d48d7b0b5e01ac22682e306921c142d28aef07463c9454f85f5095612940da823d1caa33cc572855500d62ba41a18e0518da13d469d855f0436075c50c85dd12f61ce470d847b139214fc2d28c851a86340c773892b154624c43b58e5f1dfa19c211ecae30b3a16842268ae905c62bbc15884210552185c413831f070e0db4287822f0bde07f4007823d0f011c3657285a90e8e155474a806b15d20d0c7028c6d09ea34ec2af821b03ae28642ee8d7b12f61ce470d847b13922bc42d78ae3089a0b8c1a487050a7e169457783a31e4a32146a18d031dce2b8418e8cf31dfa289c516892b15ce2a8c54f85f512621f3453d876b01b219c430089e88a1f2804577847310ba143a382cae915da2b8c035844d05c626c22afc21b05350cb663684f50436075c50c897b1a86356446086811c1a0a6c2ee8739082a19d472f897109f625b4467405595d22bbc2b582b100aa1e24196855e8e07149c436884c853f245c0e3829e8e0338343308e23105a25c44b484128d632a7c358461d867a020c30e8674851b32141468ae28dd3108416e46cf9a7631b40eb8d431a9e3564367428d827a0a32373c651119d173e1988296851b34ec6368ae1122a0a340a081f10f66173a367c65111e109ae1358708851b34ec48a8ab7156a12c40f1828c8d97240c3818ab7156a078c46046b39af627f464246b1957a20bc3ac8a5e8ca3340c3288ae4882717ac403842908250a3607c828c8ab3397c161405d80ba0f3a02ccaef15e20e8c77e8ee70ad6156472a80588d33087c33d8aec87df34ec1fa83ef0cf62a92349c9c9104a0d0c380467f838e244a09ecd3b18da13944af813d15c102ee55e87db017519ee35587b30f2901ae0358af30b49199e69d8c6d03ae350c6ac84f5043628644b6827e8cb73864575897b08f62abc48188c10d560d5232cc4a104fd194667985550ee902be0578e5e8bf313840e7406b95c22bac0358ae70fb62af405d85a88b0b106c39b44839cbe) (ReplayFast.packedGroup 6 0x1ecc0f184f70cb501de27a8d3b04362864679827c80c3383477e8e6b07460e6c34084290cea17dc72f84ff040a16b42798f1d11a220b433085d70dfe050c35a89710a4a268a02dc997122e0a7c54f8665136e231c46e80598b6224dc4b2403d95d201ac578802a807304643a5872b147100ae5768aef056215ac28e83e107ba021427081ed02321d2c39581cf007611cc28f812902421264284850b0b42175431689ce800f2bb42108aef056215ac0f680bd0486140a002ce0518da13d469d855f043633cc13e8a190bba00146428ae315d2029c0358aef15c20a0402d8179000e11fc578811908ce1194792875109be287450b803905de1a9c176872b0a9e27445738d050a4e28ac3ed84ab0b122a7c54c809d1cd603642a2844900c209146a782cf1caa3a5412a853b048e02d439c8415147e1ecc09481210176129c0158e0d09f627d402c403995ce001c5778af108ce016c002847f02f238143ed84ab153e2a6454e825315d22b8c5778a611caa01ac08c82551d2a33cc6368d3b190a1194053847f0ea2137c50b8a1d15c2036417e828108ce12ac2c480611cd63bf479283a309ea157c10d827d143217747738d4f059e14c439c841500ee011401c80e7089e16842ce809f03e228fc3d98129138a21c470686811c32388c33a8e5f007a25c204fc4b10dfe07542f484f70852386423d82f9120627143308d650a7a20b405681f5035101de5748ae315de298472a8c6d09ea34ec2af821b19e609f450c85dd00d60a0408c8061059e1ce420a8465014e11fc3a884df142e287457080d9190a353c2988e9505fa112473584671dfa3c941d188631dce18dc122813d0fb2027411384171c320224071853b016a078c21a844f03e228fc4e285a31c1a1a042fe8e230cea175c72f82f9007b04443be82b31a0a20ac0e2400795c2029c002817900b601ac5748af115de16a408c8ae3050216942708ae70fb6027c2558589153e018400382ef05da1cac43b809d0a4e1ad429d400795de2b8c14081190b4a2b9c3ed84e1013e12ac2c48a9f00c2211401e85a90b4a2b9c12a87db0ea2137c2558a1d142e162454f8a9d04ba1384571811914c2112414082530b4216740038045116e00ec11f80df062211cc36e8416800f2b8c2248245039e01dc20b87d9013a10d404485c50a7612cc0948647000d00f6251803d08e50186571844900c2266411f409f95c611243a888630eb2216404f81dd0822116204fcae30892089404f81db009a215c0e7417980d62b8c5778ae903da112457881190e560a3201ecae3007e00f4073405b957a001657885a504ca16bc679806b15c60a047028ae915de1124002805b08fe05f41768153008a00ec11f866908e60f341e5845080b701ac5718af115ce2bbc57484e11d2a3bf41d185a91e4a169457082650b5e029c1408d7b190a38147738c6d122e14fc54f82a90f9a031437684a514f61f743f0804f0432149c5178a251456341406c839502f207ac27a8d3b0abe35ec133821b19e609f450c897b0e7238344a3882515c604f42738e191caa388c340805b090507ae31b874b03b6011445b83150c86039c22b826f118e16c42278939127e168a0bccae308922bbc08c82dd02f21caa002ce951dfa2bbc03583a315c616a47928c6d09ea34ec2af8d7b04ce086c13e8a1912f61ce46428ae91dce2b84735827b03d60bb40a9803b14c2353c72a8005082a1a04706839b0cea10a472f85f709fe08142d684f31e3a234441686610bae050c1b2897105160fbc27d41eb9cd601ac5718ae715de0e8c2d48f2518da13d469d855f1af6099c10d827d143225ec39c8c8515d2029c77386371a9e04f427380051c3239547068e23082a1a0433a81eb1cbd09ee7358ae308923a5477e8aef00d60e8c2d48f2518da13d469d855f1af6099c10d827d143225ec39c828115d23b9c0be82ed02a6011401d8a611a9e08fc33484731caa001420a8681073610a42fb84ff040a16b42798f1d11a220b43308e7f0dfe0ec41d7812904f507ae307843882fb2bbc2708ae30892046414084c700ee073c0f587c702fa05e20f5c26115c62bbc3ec822708e607aa16ecaef09c20464571828102f228343a581cf116e011401d823f03aa11cc17f82ad057e115418783a905bd0aa60da81b30f9d016e6798c8515c6016c1b3426b956a277c30a426580d62ba45778ae315e2112457684e702321cac14641ed95da0ac43744179836200540068ae315de04641408449044e1f1c3ec807708e607ac18a8179065507ae0f581ed06d508f63b38ae683f72b8c04b87d710210186571844900c102ee63684e51a7609f46a18d590175029e13585a515e501765758445058e0464120824509c2131c0e78093014e04841718487045e08f413281fb0ae60172135c06b15d62bc42928ae915de16a47928ae1055216bc2d2811905c631b427a8d3b043633cc13e8a190746386c773855f058e072455682dd088a090412287bd066e078c641871d05fa2b9c6a789d70c5e2a3414a857b1af63a5420b861711e2233c1858e5512ba1b4446b8e05095e10542ac426584ca09aa16ecaeb15c628441f542a995e22bb45748aef05622bac03581190552108416e8241039d0be6557870084832bac292804905f20902274c96b15d512be57582e30686240c3b58e5512621084460882703c5))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec57784e1050204640be84c7039e2dcc197809d12c6079c0f981ef0a7612d41308165029902d657989a9028e18aa054cae915da020c5788ae5085a108457984b700562bb4572828115e626a450d81c50db21b7c2ce85a105c901fe2298ae500962bc429282c705020d8417184f711920ce42ce85a113c604a40c580a9032e01fc2b9870881072b9405a85a91e4a31b427a874f0f320a6c6bd8e0504ce320c5708ae30e3a27343df897b0e72020c72a841515e62bb41138af10746381477e8af315c22b9c2f881c71c1a251c74a80db135211e477389310271089e575841b043211e40e38ae6843321bc5798a89095615d439b870f05ea096c3fe8ae681b72b845798ae7038e111457482e315e214945448575116a097c48e8871097604d409482fb0b0a24ea05ac08315e62bb457789a9028e18aa041cae901b62bcc04180b515c22b8c23c81c715cd036e5478aea816b2b94579808313522bc40158ae881072b8c5798ae901062a242558575151e247c48e892f15d616a4570864d10de12ec20d834d09be074c3b982f504b61ff45734083843e39ac63684f515ca34143a78799053635ec702826719062b84571871d139a1efc4bd87391cae10542f48efd15e22ba46798083074616a40158f2515e62ba425b8ae110de108472b8ae30e3a320c6bd8e6b18da2a140e2871b07be0f8c74a8a8f03362bac70c89f30d02383408e8e23016a22fc1be89711282136426b8d50810733cc5798ae9096e2b84210821f1cd631b427a8d050e9e1e6414d8d7b1c0a099c6418ae30e3a27343df897b0e72395c20a85e91dfa2bbc7728a85038a29241ef83e303b227cc3408e0d023a3a545478e191c4616a47928083019a036c21541eb85ca2b920e2ca8503761ec20c1c4371cbe25240664179957a0ae209ec2bb0a2a21f42d941399cd6187208ece6b043e198201ecae115c61c7401e40bd95e602f42be41119ace2aaa073caf3157a1cf416587610ec626f2066c82d016a0b041a38ee50199038e14b80cc81b3146409c846a819b3bbc30f837909fe3bf406640bd975e15da05dcab704d502d641682c1134216bc20140a795ce248c0c1837a813f240c141407f95e20b1c29284b880ef0dcc330406b95ce197441182e080c30d1c772405b843e23aa02ac3f106d9014669d8cf31a9e14c457385b70c0101260028af30b4900f66368c83151900165708005007a18bc573403d9af631b427a8d3b0436001405380550092014450c897b1a8607742d7847f0b522b9c6a78d59007a0e1c54a8d050e8e223c51786130a1a1c9426f8061112100f663684f51a76157c7028d7b04ce1ce4053803d15de2ba45788ae1000a16a402a847f0092077423385af08362b9c77e805b1cd6353c0d8837501263a5479283a30e3a3b9c7068947104a0e6c21485f709fe08142d684f31e3a2344416843700d6353c5738d7b007a00147028ae9014e31b473f8e8112fe261426c897109f60fbc54a8d050e8e223c51786130a1a1c944f7406b8cc21a0472a8a8f09ce33cc70c8c831c4614c421c40618eda1e82028ccf304f9012663684f51a76157c7028d7b04ce086c577806b15d22b84002871d15e2029c01e811900a228644bd87390e5616bc2d4841b00aa119c23f8e951e4a0e8c7738ae71a9e016c77e80491caa2a3c5308cf31c32320c23d8531072a0fec70680831c4610e436d40499a7631b4577806b15d22b84002871d15e200f408c80511a86356473584f50abe38146bd8267043628644bd873900aa11a401c81cf0e562dcc23385a91d2a3c947738049082a16842ce809f118217b46b28d670d32078c21482310cc20ab415f882d03520d441f382de80a333cc13e40499c1a3bf474a85a91e4a0e8c39c8681082a17b433a84291cbe17dc27f82050b5a13cc78e88d1105a198473f85d70dfe050c09489711c4638642928445058e21c402483a1082d012622288290092014202acae71a9e029c01e8aef00d62ba45788ae1000a16a420d85af0b4a071c23c8efd00b631b427a8d3b0abe38146bd82671d2a3c9438e8ee70b42167402a807712f61ce40308d7b0b5234ec679807f04fa0bbc6a188771ab20abc1c3407f86ea06c45778d3b19e60e5413e8c831a8611243ce8d59082e230420e8d65047607940f084c506d50186706894707f601841ba81b101262bbc2d28e9507463b9c27a8d3b043615ac1588421151e01fc04184e7141a33cc70c8553190612c413e828b0a6229041ca811d14320c7c706847b1c4610e43b540619caa02d202acae115de01ac574800515e2046463684f51a76157c70282670e3a1cac03b897b0e72015420a8e55151e298470c8c8308f60e541fd405598da2ba45788aef00d62b840538005007a138401c807712f6046439585a9083616940e384791dfa016c7358e951e4a0e8c38e8e051dce34ec0308aef0b4a3a542d48f250746381477384f51a76086c210841300aa2a3c0418a6119e610ec2848e19190609f417e8531065a08ec50c89d71c1a233c23d80f10679018672a8061013e17b421485f709fe08142d684f31e3a234441686611d021a642eb86ff118217f45068d59094a350c4db82f31252249c1a640b59c1a3bf473583a30d02018433a8ab51cbe25c47118e190a4a111416382e30682278204fc4e1007234ec679839504fa320c6a18d591182) (q (ReplayFast.packedGroup 6 0x148c642847f0f9615546798a8915e20e8c7738f251cd63bf40628d03081e139423089610be238344a3882502720e6c28d8429137e326464b80f901fa14e407f810108e604840d4834500ee20b2042c90d102a3a540628af3153a31b427a8031120e1e6414d85a91c0a099c01f800512fa25ec39c8d4f15c200f40418523190a11fc51787470aaa33cc5788aef07463b9c7928efd15d2340c27289610be238344a388250272146c4df8c99192e03e407980fd0df61bf44b884730a9a388c1038a0b1c320eb447a884f0b6901162d78af315c200f401f8005008a2b9a041c74715e62a242fa86af00ff247c286405f888a2ba4171803d15c22bcc0e3803f000a1f2c0188a890c9a1d1c02f847f136626d411284c303b617ec306879f0b560b544f88435130e262420b837703d215dc53487a90701017e5708af3038e2a242fa825f0d5e247420b81d3098610d42fd85aa808b2b8c57987cb0a46106c10c403f95e600f40188ae1007e2af45738af30fb60b9c022403f95ce16bc574803d0b5200c401f807f15d62a3c72a8c6d09ea241c3cc855519e62bc45568d0309ca25843df829b1af625ec14a857b082a0b8c1638e1b14361d1c57989a91dfa2b841ce8771099e1da45138a2d0666051c19f859d0b4229341f98e0512ba0e6c02f407f94361d1c57989a909be16ba022c7db110615bc2ed875e807f2bcc01e8ae115c600fc55e804515cd00fe63684f519062b84571871d0d3a1e6457985a9135200f40188e6b1dfa2bc45748d7b0b5e16742d0803f1a76267c50c897b072a1d1c50d839d0ee2177c2a784cf09be289c5168aeb1c360b1c222895d066e1a4c19f83f30bd2017e57989a90e8e286c26f8aeb1e4a39ac5748e95151e395470289311c1a060a01fcaf30b5e16a44d48031007e2bac517839c807f16a401e803115e22b845738445058e2bcc2d78ae313522a0c44781c70ed2097c3e5859b09c6247445a8a77098600fa02eca2f0e8e176c02784d4807f0f3c10a860d01461b842b086e30a96283c1038a27070100f62d7803d15e600c401f8aeb0b5228bc4d4839c807b2bb4018803f15d616a43a38ae9145e00f41b0842d13a2282c4458006807f2bb45478ae8807b2bcc01e8abd15ce2b84579803d00622b8c345882e807b2b9c579803f000a150c2d48f251d2a16bc5768ae908422bc401f8aef07463b9c6bd8c6d09ea00f40eb879919062b84571871d01ea1efc4bd829b1dfa0174460805f148228fc151405f98da00f46418ae115c61c746818cf307f900fe573803d15da2bcc01f845d151e2ba201fc5af15e62bb454287cb135206ec3158031007a2ba45478aeb145e00fc17782eb09a500fe5748a8f08422b8c5708413106205740dc81b6807b16bc01e8af100562ba201ec5a915da00c457989a915d20e745178a8f15d500c6572803d15e62bc401f8ae9155a00c402485a90f89017614a815e808b2bcc3ed89fd038e0b9c31c403f95e600f45718ae10c5e2b9a01ecae515e2020c024803d007e16bc5738ae9155a2bcc2d489a914361da431184de807f16bc01f8ee515d22bc42708af10106012401e803f1dca2ba457285a915e626a45568a1b09be083c57684e702320a040e78045085a1b640c48aed0ad60ac401c851e807f020c5728af1007a2b9c5748aad00922bcc2d489a90b5e286c26f820f0e9a1d4c06d808315ca00f414085a10b3a2ba457985a90b5e01244d48f2508922bc46bd8c6d09ea34143a787991a7628644bd899f1a8639ac5768e57043e01fc210836109ce23242168e190cee06ac36c8415033607ac2f48cf30b8a06342728aa31a9e2abc4af811d051e017401f80d701a6078c6428c97119e0e340788e61061a180c30280e280bb2b941148189025e075439588f8807b2b9c578808315ca017c08c8af30b5e2b8c0248d7b15d22b842d4859d0b4213844d48a1b007a2a0c0e3876904be247432a84bb05de137c2678aeb048201741638445039e131c244833701261ad4166403d9e4a2ba42708ae518da13d4682874f0f3234ec50c897b133e320c5708ae30e3a0e542ef8e6b15da395c0f6821f056215ac2108361082a00e42f480850f62147c0d581e308e60f841ee862d07ee04a4090814d1a9e08b401e820b107e233c28982031c1e0cfc31f8e1901e233cc72f838d1d2a09e202fcee515ce02a45758af30b5e2b8c041804915c216a44d48a1b0836137c3a680db0b523c946bd8c6d09ea1d3c3cc80831a7628644bd8c8315c22b8c38e8395133e177c054805f1c3216bc0248e6b1dfa2ba45768e57043e2abc2f4811d1d2a057c066809d0445036e39b876881532bc457985af1af631b427a874f0f32020c69d8a1912f6267c6418ae115c61c741ca85df009239ac77e8ae90b523c944d48a1b01b6071c3b48e95151e247472a84bb082a137c70d895d155e17b470289311c1a10dc72f8139019a39cc05440db95d22a3c57640a99e223c4c34b8972813b2b84571871d190635ec6828c6d09b633cc136405f9c32017a041c5af15e6020c3e58ae681072bcc04e80a9016a2b940418a89018b2bc45748aef09c211244da847f05022ab45708ae70a4605f400681db05da01140a988b700721cdc334823f08e61a0c2288313076e105a04ecaf1015202d4572808315c22bcc5448ae9155a031445a821906ee076c20d8af10892) (ReplayFast.packedGroup 6 0x340c679821d0aaa29ac3e4874704622ba45368e0515ce353c4be8543115e074c20784611d2a03543a38af301ae227c03f40d59af625ec39c80851182250c2728c6f038e14da042ce1908f62bcc7738aef15d62bc434f808508520864416866103da288c25b8355099615ac43a812101a903d670c847b1caa39ac34f8aaf010610a410c882d0cc203d40f9403d846216942d7803d15cd08fe0438aa0846308c45768a8f15d101160228c6e8463015c5728aeb145e16945798ae90b5216bc15582a115dd08864fb89030441000e57280030c0e11cc1538980827b2b9409e8b9515ca04f415d87230b82182c230422d8a4e071206bc22d15e501862d680d300c2035a116c7d1157a12042f989ae84530fd455486fe844f1bac16c422393ee1a04110c4290cc2088209dc1ed027607ca03bc6d718de27cc04e8429043220b408e807715ce26fc6a74221905a086206dc5bf026a036a10ccaf11dfa0e8c07f42118d420d2a106c665153e19b2105ccf30da5081e45881b8838b2b943d38710825f2b943a38e7f1d0207144c2897f054e1de435b812e83f7103c5728747095a118432b825683e739ac72a8aed0cc217641ad85d683df2b8c64286d70a6507b672a86810d3e395457686610bb21afc23041eb925605e20f4c28704c1079e573888f0419074e572888f04ad0716266858f114d06ee0808c6f0dcd06e6735821f129106de5408d0315ca33cc2aa892b128506a647589eb0c11066646082090c91065e04387970aca10ba0a5cc8319e624ac360814a831b08b405d414b99062b8c4af814b1519062e1e68534831306640ea417d9caa05f457641479caa2bb470d8e050d3e254c73982b5028e1eba042ce1912ba02120aacab70282055423b406180c21a1a0c1c8c1054a05e20bec6610bb20fbc110400b9026002a0bcc52b02cb1284478415f823217e20aacab7156a078a04ece6b043e02141a1809c828f0fbc19840fd905a19842ec83ef01f904e63308138810b38640428e050d3d01de70c895700ed04e6214882d01fd04be21f8ae48203230c5594083810622a405440ff91a2186407f40af9c3202ba07fc0c501a61e6a07ec8c3156639ca07ccaeb0a220cfc19b40f580061bfa079c7570952085203bce0500ed03c601c81d4800b00142d240e78a561962071c29304da383c10840db8e062bc2049c3750362024a06bcf1f0e15034e78e870a819b383c4a340c59e4a13fa054c5e70bd9027e20a85ec813b27242f440858bce17a2041c5e70bd501f64b087be80ef173447e406b8cfe2bca003c00715d1017e24e8af080a7266c0aa404b852a19da024c97b133e19da022c8610eb20ae2018c75f10f500165798005157a0114024800500622bcc0258aed1506245c41c8ae6809701142d48049000a2bcc02587c515d5012e5478ae8808b00c402285af15da00f4573404595ce00c45798a9f008a16bc570800510c21f445788ae911421b0c0bc8aef15c61d64029888d04b22baa022c03100d600145728af30b5e2b843e8803100be0bbc0258759136a18c442484f1008a2b9a035caed10322b9a025c05f05de2bcc2d7800515d22bc40188421081a012c57782b10fa216f416d850503e6130202fc05f14c22ba202fc00515c200c457180e715cd012e00288a1006101165798641044a01f2002c0050b5d00ae3e588210d3500160028af30056012401889170ed22b9a01ecaf315121f2c07d402b800a00c440c8ae6800b2ba45768005151e2baa002cd7b18da13d401581d70f3225e44bd8af3008a00144ba8d0300622b9c54f87cb00962bc4577803d1cae2bb477e8ae91d2a014c4da8077091a017c5768a8f15d1017e33b84150b523c9470c8af315ce2a7c3e5806b15da2bbc15883a31dce395c2aa8e0508f61e444b0805e80ef2bb41bb825900ed014e2d4805280570114578802b15d101de5178af3124a0dec027861111e5017e2f88e0d1c46087c28e83e309b2027a029ca2f15e61f2c54f88bd0b7a248c49282150a1a0c742c381230981012e572804515e200ac574404595e616a44d48aed15d201141ce8a2f151e2baa022cae70b52286c0188af3135200f45768af115d22b94140804515d6137c10787530e9a0dec2ce85a10bea190c25288c711ba13bc36c81eb0a3901165728af3153e26a4171844d069217d405e84a50fc22ab4171844d06922b9427b804b0502286c4d48aed0842137c01f820f118e155c0c984ef00a629ca01fca1b072100f6574803d15d62a3c576403d95ce2b8c01e8049006219945798a9f13522bb41b0899715d21084570841b143616a426f874d06f6190c46384ef12ca0f943d8403d95ce2b84018838f15ca2bcc3e58af115d21f4c015403195c200c4579803f000a011401e8ae715e62af4417868d0d1e21e2022c5af008a2ba402f8aeb05c635ec5758c6d09ea00c448387990aaa33cc5788ae9155a340c27289610f7e0a6c4bd82950af62bcc01f80050be2386c4ae86931a9e35642d48aef07463b9c7928e6b1dfa3a545308e550d9619d44988e5e80bf01145758ae300be2b9a022c5af15ce2bcc2d4803d006200fc00280830f9601146bd8a89010a2bcc01f800515c216a40188747007a020c4da87370bf61e8c4d9891f15d228bc577804f06d201142d0859d1d2a35ec63684f5120e1e6414d8e0504ce25f44bd87391a9e))) (q (q (ReplayFast.packedGroup 6 0xc5c20c88450bca35ec4bd847b12063a54042426d89da02da133caf115d21384002807d0232109c134858908fe296422a825b01e30664040807b01e1066634a8a35012607520aecee715de34ec324818301f901864d085ff018a018403f415191fe35ea070c1b115e20384263413d95c6005444280aa8277087410d829b04ce295c4bd87391d2a11142248e1919060664054cee715de11ec73580a880fb01f45728a2f0b5226a41ce85ae80fb01f4577413186c20542088c1b100f60dd4197407d800a00ac5748a9f0542381420c8ae51a0616a469d85a51cd62bc42c48cf30aaa1d1c10e8a6b00fa044423f8a5514b226a409d8ee70e72096c5718c851256353c0988449084e09a404383610ad6170c50a8a0d08e904c672a826b1af605e474a80fc8223381403e8ae50e8e00145748a2f0b5200ac2d788770a9e237409d81111caa10b4547815d13610446002802b15d22a7c1508a9d15ca1d1c51785a90b5e283c50e8a17027a0aac77388771d2a381403e8d0319e608742aa8a6b081e106469d85a51cd62a645cf873913ee088c2148219105a19844258a690f4a1db415981311206143423d81c71c323214545892b12960442135c759105d08a672a8e05000a106439c84271cd6088c07a82e30451099622484e1084e00ac134889d012e00cc3aa84c70f15096e20d898a827734ec681881319e60874572855514d628644bd86b301b104462958d4f155501f62d785a915ca2a7c03e8e95000a2ba420c802b1a76340c4098cf3043a15545358a1918de139429580550e721d1c57884e1054228bc2d28e6b153a21dc2a782ab141e3b9c50e8a17027a0444213802b04d2021c1b080e70e6626c45508a35098e0eac2c641119caa27dc1118429030608646bd882d1106198442583570ffa353c088407d800a2ba420c802b1a76340c4098cf3043a2b942aa8a6b143231bc272852b00aa1ce43a3840f15e22a7c27082a1145e16a413485a51cd611fc52a89a9136a3b9c12d804f1d2a077409d8e95000a106439c8ae50e8e1554207802b0542109c51782691a7639ac5788c851906184c44781d311260d7c216835708c211cc4a58e551a9e213c4fb895f1c3210a44e28aaf00f904ee13280050542109c1af85d7027509965718613111e074c1ab84611a9e1ff44af8d67138a088c72a808701ce28d212dc47f15ca1d1c0028ae9084e28bc2d4826915e22a7454c85890786287412d8c8311262b943a38a2f190a320c309888f06be0d5c12384731326095c3bc425b9d2a00140158ae9153e0a8454e8a5515ca1d1c2d48ab1145e0f0c50e813d13523b9c23f84191a76340c4098cf3043a15545358a1918de139429580550e7209a42d28e6b153204ec5718613111e1bcc1ab8a69048e0a4c6a7880f0ede264c538855b1af61bd407e88431ca904ee773800508321ce4637842715e21b5c1af8293034204ea12bc2c9058e1b1211bc2370645091e57283ad11d1090e263864a8463320c5718d3b02f22304109820b8d5627fa073c1af11c9015669d89d700aa196206ccd3b1386086c5408a191a062b9467985551256039a06ac3f101b102a634f8a23015210a406a8218840b1cdc31340fd955e027c21480fd043101f603e821883e709f4324802b1a7507be2e9829b0a8634ec10d41a195de15ac1588a0d0fe9062620385c48277395411140ab84d200344d3807b01461b92052c0a5015504e60d08188825f05e455740d79a06082c572407d80fa20b206ac82d016b047403e408593ee04e203fc5af040901f634f8e6b027501de13a829880af2b9409386ee808b255c080891b12a500f61bb884680571694579823115122ba453684271c0a16a42d780571a062b946798555043a29ac3e4803d1cd600ac1718ae70a861f2c05a8aef1dce2a2c6a7897d00ee32140db89d70e723a5454789b91caa097c0228681013e10a410c882d0cc208a42eb81f1081e386c0f640458a86169457985af00ae340c57288c1138a35ec02281ee80ef015c6818cf3043a2b942aa8a6b0f9225f46a78ae9046200f401585a515e62b9c3e580770b1216bc05a8aef1dce150c57882c7068639ac5448a6d1c0a16a474a8a8f137239541bb825f01ae11fc6bd812f12f61ce44fb8429043220b433089030d0211ec4608e1b1286172427240778b4a2bcc54489d90b0500ae01e8e6b00ae340c679821d15ca155453587c90e8e08c42d28af315d229b470285a90b5e2bac51782ab00fe3214495807d15ce353c2a1840f036e17844eb802b1af6126c42f89c708c201dc46f8e9510f2021434689c518de07ba03bc05715d608c401e807f15ce103c0158d7b093611846818cf3043a2b942aa8a6b0f923214495807d0a86353c0db89d71c0a16945798ae914da17842d785a9145e0aac73587470c6a31bc0f78e95138a0212015c0571a0633cc10e8ae50aaa29ac3e4807f190a24ac03e8231007a2b9c2a18d4f036e275c70285a515e62ba453685e115d6103c2d785a9145e0aac7738aef1cd61d1c4608e9501aa3a547028e19046200f403f8ae70a86015c6428d4f036e23046818cf3043a2b942aa8a6b0f9224ac03e89d708f616945798ae914da178457185af0b522bac51782ab1dce2bbc7358747043e01dc015808481ab03d40f88461010901fe02b8ae50b5e16a42d28af315d628bc155803d1cd6) (ReplayFast.packedGroup 6 0x7600e8ae880fb086c50c8a57144229aa010c1b90582018200ec01d1cae2a7c7358aed043e16a4002802b05422bbc3e28d7b1a7633cc10e821b0b1201f42d78361084623344d48a1b09be083c3a380211906082450c897b133e2bc4682892b011a177c77285a51dfa026c7888f1309ba162454f807d003a2bb41b08005084600ac46685af05422bbc50d89a91dfa169469d85a91cae3b943e28d7b19e6137c10787470042320c1048d051256087410d8a19133e25ec10f8e6b1c0a3a544dc87391c3227dc2148055010a047426d8697105a05e41aa820700c1026e74a8aaf010902360c186491a9d01564bd8e1908f6196c48187eb0a5500861b080050846021c1348af10502112450a89d3085a11d452386d90252026c16284b8803b16bc03e85a9000a16945788b9f15d206745778205003a2bc402a800500fa04645cf85a50b5216bc0ce8ae919e62a7c73585890e56044474a821d000a00ac69d821b05361ecc57881190e56353c52b81291906082432489d7009609a4353812100f6151c119885b1caa13841ba82ed134e028c26581490746109c77e802110e2386457887ef0a26191c25c848f075e3b9c7028e7f02dd008601089010ba900860158d3b043a086c3d98a571906082432489d705de28fc7738085155e23044e28d7b12be1d4444280ab125609dc18383051a0a1e3c4e8849e803b162454f807d15e2015409488711c32132c002802b0f66008400e8ae90b5e33cc2d48d3b0b4a39ac5cf8e05021e2e9c04687ef0a2604e428486470972080c23f82c91a9e0d740978ee701c2102409d85951af60134309824d0c9d0386002802b1a76087410d8a570832179474a8af10232109c20b8335048a0e7c72a89d31cfe0542046c00515d2381420c8a9f084e16842ce8e95005601f402a812115e204a426581490b1221c470c87b3023216bc69d8cf3043a086c2d485a51cd62e7c4ca808d017608cc6a785e50baa295c21d8417066a04c41228e551dce274c0a8408d800a2ba47028419084e3a5403e805502422bc409484cb029204642d78b9f0b1205340468005005610ec2ea85630646117c1d380e1049e12e40ba85d0811b105c19a8131048a39540a989d30ba2320c0bb8d050119043e0028ae91c0a106421385a10b3a3a542c4807d15e2015409488711c32132c01587b3147e00842d78d3b19e6087410d85a90b4a2e7c087800515d2106402a807d15e204642d785a9173e0d8409882451caa054c4e985d1190602346828a2f0e8e061c4e886b4821f20c44d284171906082450c810f15e228bc3a3825713a21142087cd05125614ac4eb85e108f604f42c48a9f00fa2bc402a812910e200140158d3b19e6087410d820914322ba420c8a3f125614ac2f087b313ae132c00c85af0b521694735847f14b226a412d8451141a191c0d08ee718de28c42b18e550446043c149413d90ee149c25c8a31074e04bc773813d000a00ac69d8cf3041224ac29585af0b52169454f8e6b0442088c0a081830aa235ec149875113fa31ba102cae30222274c0af419d935204ba0b7c47b044105461108c8308f6082427e4149804200740ce89ce827b08fc72a412f8c4e0b9c48f803e811b00140158d3b19e6087410d820914323b9c2c48a9f00fa2bc409488710f6628fc01080190b5e16a42d28e6b125614ac4eb85e1011a050c0a085d70aa2088c149815103050236578812910e23864002802b0f6628fc69d852b13ae02a44e2895f1a9d015602a8005005604bc0d8826904de01f454f858901262ba409e803503aa11542478ee7055a2bc415f84730dfe34ec6a78cf30222320c1048649043a086c50c84b106ea163421385af0b5216947358e0508323a544dc84170b3a168470c85e108760eac55082df1caa0d4c0a4822080ab0014015812f036209a4137807d153e16240498ae9027a00d40ea8455091e3b9c37f8d3b1a9e33cc0888c830412192410e821b143212c41338af1074616bc2d485a51cd63bf417782e3060621dc70c8e05011a28bc20c85e11caa3414495805508f6240c74a8084827b00140158d3b153e04bc6a78cf30222320c1048649043a086c50c8093096206c413783750b1a07741338ae9084e16bc03e85a904d216947358af1173e162406380d1027a35ec74a89b912f601242ce85a11c32040c0b78d3b043a086c6418209143225ec0518af107463bf41e083ab0802114473f8aa11a0a123c72a892b1dce02140c18aae82df105c1778877145e341449581831c0a02a41738654825f09bc1338af115d22a7c2708005005601f408c84270b5e34ec679821d043616a413485a51cd62e7c2c4872b02be06543a58039146a076c01989d30ba218bc0e380d119063a546bd8209143225ec0248275043a086c1048a1912f61bfc57883a3000a109c77e8455055a09b45cc874d0e8e1cdc102804f1a0a21a477386d91256154c0778e5502de021468a812e84eb07540f18d4f0c92230413a8a1b08de381477380f484eb137c13a84df0e9a1cdc4348729090a122c18b42758e9a081477381a1045109be1338af115d21384002807d0232109c2d78589010e020403d8e5509621cac0af81950072076c01989d30dfe07546418455055a09b43a68737000a00ac69d8cf3043a086c1048a191c322bc41d18ae90b5e16a42d28a9f1cd63bf43b48ee71c0a)) (q (ReplayFast.packedGroup 6 0x2bca024ca19009102be00e87068157141c0374077805609a404381210ad6216c0fb81b500ed026657186650ab60e141134091813202440fb40958c8a2bba044c02b000901e62b5877a80ef08d411e406592f602a202fcae91c0a0d0c20c85e48083131c3c581ce805f08245728d030aaa07aa011c813152628644bd88ef1af5007600e8aeb173e008c2d78005026226e45744023803a008c0028ae9084e2bac1718445082d008e57785a91dce16bc0178c8315c600745758a9f00462bc41638e1b0b4a39ac0028a9d0b120d8412f8aed1caa2a2453f803115ca223c5748e0515160d0c20c85e50e8e036423d80410576175c30380db0389010674a822080632bac578824113da21c2017c01d15d601dc017800511aa2ba2017c589153e2bc400e8aeb058e00c40118b9f00f200bc00785af04be04c42528ae915de18dc02f402f8b5e00745758a9f06e2162457882c70062073c03c836115da008c020825f15de12945448ae9024200745758005005e2bc403b82c7092214842228047064e019203cca9f06e22bc400e80770b122bac1638031088a008c00280790b5e003c54f836115da2bc400e858915d60b1c0188023000a097c2528a8315de18dc08f8ae915161cfc040826480f3073c02383270b5e010412f8aef094a2ba4166808104c901de00e8aeb05c62ba2032c59d049e08bc22f405792060212020c01d15d62e7c098800513722ba2018c37512c5008e5788023003a2bac23f858913522bbc26584bf024a2a7c163800514b22e7c2228031011201ec33c80410daa0f441b882450146076c112805718de030405f85c715c61cec023824b0b15015e018801d15d62a7c57885890082001401585a9004611fc4d48aef13b6021c74a8e7f1caa353c3d98d3b1026295c14883a31dce29542d28e6b1dfa075c032864913ae0a542bd8aaf01090106002803100f62bc4011801d15d611fc2c489a915de132c25f812501320254163889b0a4214445258a5914aa169402b8c6f008228345744057803a2bac578802308fe16242d489a915de132c25f8005005600c40438a9f058e353c3d98d3b13b6204c52b8099012a0a4444d85210a2209a452a8e1b0b4a075c32489d7052a15ec02b807700ca3a540554057803a16a44d48aef15e22a7c57582c708fe16240118d4f000a00ac3d98d3b13b6340c4098a570522075c32489d7052a15ec0438e5515da0224572889b0a4e132c427801907463b9c4d9807914b2295470d85a51cd63bf45718c83111e015c11286251d2a35ec4608aaf013e02142148e810bae03fc4bf8143105a1544109817c815739545578aed00322bc457783a31dce39ac77e80850bae26540a1856901522834701406583ae19244b689c4806300142d489a915de2bc454f801d15d60b1c23f85890046353c01587b31a76276c4098a57099612fc0928099012a0a4444d85210a2204840f8826907463b9c5258a5914aa386c2d28e6b1dfa151c0fb81b10ad63954018804118de075c32489d7052a15ec4b689c5155e019404f87351c0607b414780ff1d2a20b2032caeb048a073c0008ae88063001401585a913522bbc011801d15d611fc2c48af1099612fc04c812104d207dc2b58e5515da158c2b48a9f088a0b1c6a787b31a76276c4098a57024a025444d85211dce26cc4da8a4b14b2295470d85a51cd62e7c73f86d507a2091405181db00ca26dc0188ae3190a3a546bd8077152606dc4cf897b118218542bd80aa80cb001472a8d4f005634ec4098a57052209a47358c6f0e6a075c70186490bba275c2bd80ae808315ac5768aeb0cf215a422282c7008209a457581db136e2b8c03b804701860c9a020c245039e00045744023800a00ac1348d3b0b5226a47738aef00f2292c52c8a5515e22a7c00e8aeb058e169473585890082008c5768e5500ca075437f81e30102353c148844513060dc404b8547098e076c12089b718de1cd440981d71c06295c32485dd13ae15ec057c005005634ec4098a5718de075c32489d704d21cd470186511d2a2714111409780c625ba032c01700ca00144d48aef00f200743898aea811b005c57582cd006a109c064832880cb007457582e315d1008e002808d0846162454f8af1003a01e44d48aef00ca320c0158269010e039c69d8aeb058e008c1b08679130607741908d4f19e608243248005005634ec54f801d14aa16a44d48aef0082019464189c30436082450c8225011a0bbc4d98e1b15d616944b3879f1af634144cf897b125605140c18e95151e380c054402387a6031c0118362811b001400e806f15d501960158269010e039c575845309ce19e419a4041800a26a4577801d15d62a7c03c858915e20b1c020806515160752032cae308a600ac134808100ca0f5404b80b101190106002801d15d62a7c03c8ae308a626a45778af1058e1624574804115c6114c0158269010201941ea809706e2023602383d1098e01c42a3407995e200745758589011a2b9403c8ae9015e145c44c40af88fe2bc44d48aef0992232c153888b147502ae4ae822080f30bbc0468ae514b2295423f8af1003a2bac16385a5000a1624574833b088a226421383290a4e06ac026876913f62bbc26482ad09c21cc425f877908b60a1c441888f15c6291c088807908f9023623f858908aa26a45774021955e047441680af0041) (ReplayFast.packedGroup 6 0xb82077c37f0afd037603d87d8800f16bc003855515c9030623f8af108e628f205cc50115e102de03687290a8e12940da8576812b1bc405c8392811f06cc57981b5018202f2045caed0aca07f406e8396800f16a400282690b4a2bcc003808b15de286c4d480950b521694579808b15de26a450d8005147e290468b80b70b4a2bcc57789a91436023c26f81c915d102de576808708460bc41b083990de209744f3876509be28245758445152102560cd81d901020254002808115e62bbc4d48a1b147e290468b842305e20d8437881bd0eca137c5048aeb088a1ab204acaed15060324047883d01ee1c6426f8af106ee018c03883d715d5023e57987530e9a1cdc3b48ae68117023c57880071a2e34540cf81a5081a102c04a808f15e2046405b82bf09920f9c0458ae8816f066c049872b15d102562ea812f0ae6066c15f83ed07b1022e156808a811f02245788119011e2bac002813104d2345c68a819f034a0414578808f15d6001409885a515e6345468b87c3033e069415f84c9012a06d40648ae708fe007422a80ef0ae617540fa841f0876105c1bb83bb021e205204acaf109920afc0478aeb000a04c42d28af304d2345468b87c3033e069404a847f08aa2b9c2c4857301de03ec13087db0baa07d420f843b082e0ddc1dd810f0249025600f8493131a023c57585a9000a001c0988cf31a2a2adc0448af102321694579800504d234ec5748e05084e02540028ae9084e381455b85a515e61b1c50d80b715ce353c019801d048a12ac20b87db1af604ea04ac4df0ea2083c3a9874d1af6025439b8ae71a9e17443b482450276105a082c19b010205fc5738139010216945798269019204bc20f843b020a105c065837704b504e62a3806d025e107c21d80d1082e09140198ae8825f16842ce83e90baa056c2b98563046d043e486844314fe112c37c899d0cf903ee0b18169097903be0b681730979032657981b50956030600e8ae6811f0014574842703be211c122811915e1001e0028007011e03045758ae90192001404081c903350326573808908fe169457981df01920aa41348547122e0b8c2fa84a50b4216740fc822f0916121416840c984d22bb408789aa8183023c2d28af3000a030448b837703962ba2060cae7011e001c23f85a515e616a400282691a2e34540cf81a5003a1c9c2fa85410afa2bc404a86c90fc211a408c8131009e1f3453d88770a4e28ac40181f50baa15cc57480c900ea066c077816d02c60982047c00708fe169457985a915de286c573801d011e137c3a9874d06f604e2047c5a515e62b9c00e8aef15d6023c09c4007800e2b9a059c6c701822ba2047c5a515e6245c047409582ce05c4130408f8b5200145768423010e169457989a91a2e34540cf81a506de249449186550b421674356843d0baa15941ff83f7072d00c63a880fa800f00c42d28af30b52001468b8d15033e0694059812f15de04c448b85a9000a001c04a81a51a2e34540cf80b3025e2bbc2d28af102322bcc00e87c10f720b5c04785a10b3a15cc1e383cd15fa01cc20f84170e562ba2018c5a515e60074003800515d6111409e8141077a00c20a0caeb0282020403d819b15e20464120821682832bac68b8d15033e069451f8a410b42167457881190a4a0b1c30d8afd083e05ec2c68093031504f65778139122e2bb44908334827304e457989a9000a28fc52087690af22bb425288ed08462a9a09cc37706c229e2098ca3f14821644576412f8b4a2bcc0028a1b1352137c2d0859d0ea61d341bd87690c862bb44828196812b169457985a9000a069451f8a4115c605fc0cd812f122e24944918aed0976021c2168a5b012904be57185a515e600140978ae308920a0457884550b0215cc1e682b70b3904be5778a1b135210c426f80fb841e0472059c5a515e6007400287c11a2e34543dc837706c20ef41df83b507722bb4236876915de023c0bf84550335023e332813908aa0762003c5a515e61f0468b8d150f722b9c00e80070cca04bc4d48aef011e0ddc0598361077a0efc1da83b915da11b422a813903b102ce57881af0279023e00280070b4a2bcc09789a915de06d457381a51a2e34540cf87b90f8204c407d8a7f122e243416b8af1036206bc3e1808f0b4a2bcc48b8af10cca0074002813915d614940bd841f0baa0b1c30d408f83b2023c22a85730baa07d422586f90d71023e0d881af15d6149433c808f02f6131c20280b2827b09041224139932e19aa098ca3f14822bb40438a5a825f16945798ae7003a06d40028d171a2a067c0d282a90b7a223457684a5010e108c2b683970172066c1ff83f90ba9001e2d28af315ce00740d881af036a16a40028ae3000e2b8c14085a515e6001468b8d15033e06944d48af115de05fc0cd84550ae60f3422185d4800f0aa4446857d15da249449186f709762bac01f84df0d8e001a088c01d022104963ed801d0aed0476134831482230dfc2bb410f810e039a07bcaf30af2007457340e1811234ec6418a930c92052c47840db95ce1c8c22085b8808b34ec02240d991e22304105853081930bb401981530b15030e1348a7d018d01164a981550089030617180f6817f34ec6818cf3043a2b942aa8a6b0c92204c50c897b01b209fc6bd8c8511fe1942052caef014a04841b540b195e6007450240af815e)))) (q (q (ReplayFast.packedGroup 6 0x1e40ab802715da0f741f0800504d22b94044808705de2ba42d0859d04921754084862d148e144c0c8803b01221d02013c6d90492008e211826915ca022404385a10b3a18b40c9819101220bc40148026804300142d281b315da108c3a9874d00de2b940ab8ae7003a09a404480870062098457185a10b3a0a1c13980b706ee022c01082ef11ba013c0fd883115d205c432f843b0a52008c2978af10baa18b4289818e804716a40158d3b03b216ec2ce85af04d209840898287023a2a5c1398ae319060d8421185a5010e2a845778145030e2b9c2fa81f5003a15fc0a8815b1a9e3b9410f802b1a76001c6bd819f1436048c20b8065007e10ec26f805d009e395c4668753014e34140118af11dfa39ac6798a9300fa24ac14a8677030a026c324816480432bb42d2874d0ea602dc0b9821f00de2b940448d3b036635ec0f58d0519e608740038a6b133e28644bd8a1b028a2b9c6a78649000a00c4641892b0306177c72b8e6b13ee0ddc4af826902ae098413982871d2a021c43b85271dfa02840d680bd004216940d980bd1dfa2bc4576821f00de022469d8d7b03d63414679821d000e29ac4cf8a1912f6177c002859d0b42108c72b83dd030a01cc0028269010e021424b88a4810b04e457940738ca63b9404d40218e3e3b94238812300e62abc010808501aa233a050c75306ee2b940188ae30846055c00e82690112021c0a284bb01de05c40b0865f094a061c521857101420bc43c280c2817b3bf45788aed043e01bc0448d3b1af607ac6828cf3043a001c535899f143225ec2ef80050b3a16842118269010e169472b818b0342061c24b83dd1dca061404d40b780de2b940448d3b0b4a06cc6bd81eb1a0a33cc10e800714d6267c50c897b028a2b9c6a78649000a00c4641892b0306177c134815704c209cc2ce85a115da108c74a8753003a021c72b85f5017a02dc0b88af11dfa087c0d2836104ba125c0c381e91dca0f747358aaf030a0212037c5a5028a286c3a3806f09be16ba037caed03fa00140378aea83fb24845754027804e07f2106c6a30421081e72b8aed1dfa0082102c9c5000e257a101c11f06d5019e505897713a2264200ccaef15d60b8c098801900ce1cfa0decae3190a1b5c13840c780f6031a00cc01915c1031640b89970379030600f801b018101de062807715e507a609981370c422bca00ac015134d0316134802b146501fe03f85a5018903d607a8aec827b00ac09e405580aa2baa0a3c1e9028d02de45e8a4515e5019e03380b6826304c4570410f821e0012100c78315c1075e3a7823080d700740354041805601020b6c16d03ad02960528004832f09a444e4095832e025457940798aba01e2079c0f315d507f613480d0815b07fc05640ab81560012073c02b01cd07ee1bb86ac83f3007452f41ef83de2b9a0fbc427010e0b0a0fac25d12661ec20ecc02b1a76204a0bec01d02f90236679802e80ff076403f4019803202320bec17d14bd07ae0448d3b102500ae015800483d300ac00241d98b4a16b205fc0bf15e502e605c8af280e701cc579401380262bca01fc03f15e501960328af2824b0494579402380462bca088c11115e501e603c8af281df03bc579401d803a2bca0ebc26b15e5072e12d8af283930f2457941c78c8a2bca0dec20d15e5017602e8af2814f029c57941b9847a2bca029c05315e506de23c8af283671f1457941ab838e2bca0d2c8f715e506861c98af2833f279c579419d93fa2bca0cdc75d15e5065e4768af28317219457941878de22bca0bec5f315e500260048af282ef0f0c579417586d22bca0b9c37b15e505c61bf8af282df26cc579416d97622bca0b4ca5315e5059e48f8af282c729fc579415d94ba2bca0adc7dd15e505463f08af2829f2ea4579414d923a2bca0a2c9a915e5050e4da8af2828309144d240b395d602cc3ff8898827b077432f85670081042e050810a82732bbc4d48005143609a41c44131884e1e0a087c0eb01da0bfa081c7470c65032626481030f05011634f80448163207c57940ad95e626a40584073802602ac576406580262bb45758a8f15d1004e1bb800500262bac4dc8ae88027004c2ce85a10b5e16a448b85a5123e24741bb8ae7007e26a411289b515e2076c5778005005634ec1348e9515d238144dc842702be106470c81b100f603741008d4f15c6320c20d89c318de0bdc128821b19e602b41a7820903e602ec6bd8a190bc20364032403f95ce004c2d780050b4a2ea41bb80c9015e00fc06e811d029e2ba4395831a807f16942d7891715ce2ea4057891f0b52247407780050056032446f8d4f1af634ec54b821b000e1f9c6828a6b143225ec4cf8e951cd6381439c803f190609a40158aef10b63954543815c802716bc2d489170b4a2ea448f891d06ee2b9410a807315d238140878ae5000a26e45758a2f083216bc0158d3b1cd6001c0ed88df0c2225dc3ae89d115e23bf45778ee71116140c1d184e11caa131c0e78ae71a9e02fc07d8cf30e72026c0828d7b04aa178c009410f844a03bc57341059a0608745358ae502f200bc2728793190903ee34481fa81ef0f6c0f4852e81df007407740738b5e16a400282690056247c48e8377001a06c403d807301ba08040518ae315d22b9c00e8ae5042a09a41bb89f915d628bc46c840f0a1a134453287491066) (q (ReplayFast.packedGroup 6 0x2fc014814f02d2386410e87391caa32146bd8a7500fa24ac046805500de1a7c4a98e95013d003e573802f002604545778ae915e2138408884a5003a035405881dd013a00146a7802b1a7600f4679821d14ea19242d48ae7017e2b94574842702ca0bbc4d28e95085a004c08884a5003a0354058802f0dda103c08a8ee715de09a4007816703ce31bc1af81350ca207544a580c1138a0ef40b0400f800a353c2d4802b15ce02fc017801d0dda11fc2d0859d15d2004c08a8ee715de2b945788d3b190a032c00781691af602340b086630eee008c35081a30e7e00b418c400f800a353c2d4802b15ce02fc6798ae9084e00bc00981151dce2bbc5728af11a0609a4003801d18de0d7c06481bd0e7e07540b0811f057e198c1de804b0ef2003c01280f6819700146a785a900562b9c05f8cf3005e0074376847f08922ba42138013022a3b9c5778af11a0609a400380cb000a33cc6818c851256381457484191a9e16a40158ae7017e1ce472a802f003a1bb42248013022a3b9c5778ae51a7605a46bd808d01fa058440086630eee037c07282e1041a092407688330929032e637835f037a1cfc0b0811f077e012c06f824b0ba102be09b813302de143204fc05b085220b40ad409d800a109c1348081113a00cc020409b800a109c0158269010e0ac42b588e500ce07dc264810a807b00f4574405d9256139408e8c84807b0014017801315ce16bc08a8aef13a600f408c8af0807b0014213814105d200f2025c4e1007b001426380dd039d00be00280210a922bb2009cae9007a2bb4009809f0136032c04e8377000a16a425d89b915d639545768cf3005e16bc07788df02ae2bbc597811f024200142d484bb02722b8c4dc8aeb15ce058c07788df02ae00142d480ef03b626e457584bb15e2057c6a7802b1a7604e464182090c92087410d897915c638642138e6b1d2a012c0028af109c20e8c77e8ee7005634ec134800705da1cac121807b0962017417784bb145e153c4e880eb02a21d2417f405d9a0a381449584190cb21794002807b04d21d2453381748097105c2ce800515e2109c134802b088e032421d84e10b5234ec6a78ae7001a024c00a807b09620eac1e283c103321144156847f05be02bc1a98d7b047638142d2813a805f00ac69d8cf3043a086c6a781ef0b5238645758e6b1d2a39545768ae715ca02fc53a840f00ba25e45778ee71c0a012c090847b0246126c0e98d7b190a00bc2d780f481df2b9c06880ee82c7242420d80b700d504e600285a913a60c6c2d782ef0d4e055c06e8af102be2bba091c35508c2058c2d7403d800a0ddc1348423010e16a40108933013a004c0918ae902722a84090884107be11d457180050b52008400981230136032c04e8933007a2bac043842306ee09a4573801d02722a8409082f10d2a24240a880b70dd900f60028423007a2ba2083c005020e080208ec11d18dd015e2d28efd03fe3a5400b80051cd61fd472a805682eb169402b41738b4a05da0b8c5a503fd050e2d2814282df16940b7416d8b4a05f200cc5a5003102e62d280b8817f169405f40138b4a004a057c5a5015d04962d281248223169408840b18b4a02c2056c5a5015903be2d280ee803b169400e40618b4a01820b4c5a502d9059e2d281ca81eb169407a41658b4a07220b1c5a5044102a62d280a882c3169411440fd8b4a03f20aec5a50445056e2d2821882af16940e340c58b4a031207fc5a501fd01762d2805c80d7169403540538b4a014a0a8c5a5036d053e2d281aa829b1694486414b8b4a07e20a2c5a5136d04e62d2819e823b16940ce411b8b4a206a08bc5a5033504562d28768822716942fa41098b4a2052075c5a502e903562d2817081a3169452740cf8b4a05a2065c5a502cd030e2d28162817b16940ae40b78b4a056a053c5a5064902862d28150813f169440b409d8b4a053a04dc5a5029902562d281448123169441a40838b4a15f2013c083004d023e5758e1b01172ba47028918811333cc69d8d03102628644bd8e6b011a24ac4ae852b013a3954042c6cb013d01e60c684b080b706a402d8aec808b34ec32481830089013602686130651018e4e1821b0d3a2862028cd4f1a76052c008cc8315c6233c1058050801f0044007800d03a2073451a40178b4a005c577807915cd005e2d2801700c62b940bf800480c7005c571800501d62ba457381ff00420014192801d04d212ac0b680ce802f1694015800503fe2bc43a88081003e005c134825315ce151c192819d00c601b40388239019602142028188810b2b9c44281b880f300840ff8145106a02ba02bc6ff0962015a039ce6b0dfe1982037c6810c7501965118082807f264c4ce82468077027c454863a806304640ca4029810e10cc06840279cae2bb410f863a80430084577800505422ba2011c6a30e2d0086574802115d62a3c57640218b4a051450d802109be16ba010c5af000a16940d98aed08463a543a9874d00de2b940ab8d0519e608740038a6b011234ec50d81451a9e1924573801d1af607ac50c897b010e395c01081b5036206bc047857f00f222340b981871cd60f7410f817b009227dc013811b022a045c139823b11822bc401186d9085a320c49585cb040d009e57885a5036600840a28a1b00de2b94573801d036a223457680050846021c2bf8187012a) (ReplayFast.packedGroup 6 0x1ec2a3859d0b4201e40028375001616a45748e05003627e470c401b95ce029c6bd802b1a76000c64189c304362a4c4bc897b000e33cc4958179133e177c0108013022a3a54054400b95e200141348ae7014e06d4012837506e2002c572874b04c20a1c6828e050b52008400985af022a2bbc5748e950002006a005c0051c0a009c012837515ce0dc42d48021002616bc08a8aef15d23b9c1b08e551d2a029c6bd80a1016e00ac69d80031906270c10d8d4f0e8e2bc477e850d0746002c70d80b300620d0c02f8a8b03c62a0452b864912f623040114027800a16a45738021002616bc08a8aef15d23b9c01283611caa0dd474a80a71af602840158d3b0006320c4e1821b01a22bc477e81db0746057c5728d03150225e44cf897b1c0a002c39c8343011a244400b869f1186386c028838f18dd0096002802513722ba2012c0050b522b9c01080131d2a16bc08a8aef15e20e8c77e8ee70b42167470c80a71af606d40158d3b0006320c4e1821b04d2353c5748e05084e13840058ae51a0a0464549864912f201244bd847b00360a1c3f982611ace054c3a588c100ea01ec00a869f0a8e0ecc03c8aa11caa005a011c47b0d3e005a00dc5a915ce008400985af016e0284575804f00062b8c4cb8665003a006c42981671212106c0a2888100b1006e0028e1915ce029c6bd802b1a76000c64189c304362a4c4bc897b08f601242d48021002616bc08a8aef15e20e8c77e8ee70b4216740da8ae31a9e31bc070869f001e048403b8129099639540a4801706b21fbc05d80e908bd005e0108a2300ca254c214805b004d003e0028af102321384213826901e200142138af107463bf4010801b156e0ab45118065085203fc416805b12a63954043856b0aa5002e0028ae9084e16a45738021002616bc08a80b701422bac027800315c6265c332801d111e0a7407980530c26298c1c78a2f015e040c4a888c502e6164c06781c102b206fc005800300262b9c09f816b013216642cf81c307160a24131400b818a287406d4003800a000c010854915d9000e6a7802b1a76002c679821d14ea192400187b30522340c4098a5715ce02fc14a800f0af62b943a38aeb002e2bbc77385a901563954047803b1d2a10a42d7815b105a016c35288c1040a01746bd401780262b9c00e811b0b5d003e2d7800b15ca1d1c001801315ce0454574802300162b9451788df004a2b9c009811515de04b457488df00162b94517812701d600ac0018d3b081e003c6bd8e0502423b9c003847f0a062bc426588ab093e129412e85a919e6041474a8016804b16a443b4023804611fc0b7811115e21294506402395de28bc0098ae7003a020c089831d016e028457884a50a1a1194455401780561ecc6a78d3b1026295c4bd8e55052208ac39c81f108c201bc340801302ba10a4735815b05ae20b421281bb00b5003e001801315ce02b40b8814b024a2bbc578847f094a0484265836b15d1002e001801315ce16bc08a8aef0242002c0a5812515e211fc25284cb06d62ba2005c005001606c406e400b800a0a04005874b148e274c5744001800a00c41b88000801700141b88ae905d20c6a001cae90016000c0078aeb089a0b8c0218af080170014001800f0b2e2baa001c0050b522b9c01780130b5e04547738aef001e386c575802b1a7609a40038d4f1a06002c4098cf3017e08745358979052a15ec0168e0508f62ba41a180031caa021c219856b004a001457480031caa10cc573802f002616bc08a8aef0562003c57580230e5a005c6bd8d4f005634ec0038d0319e60874535864915ca1d1c578808d118232141f8894b111e08b427440258d3e00d40cb803300823a540124035800a2ba40018e5508662b9c01780130b5e045457782b1001e2bac011872d15e213a42398b57128a0e0c12c4023800a2b9c01780130b5e045457782690006395404380e7001e2bac57484e70601000e574800f15d60b8c002802f1a9e16a40158ae7017e003c69d8d030016204c0038cf3043a29ac4bc82950af6386c575808b00762ba400b8d7b0c922b943a380130b5e04545778af107463bf47738e9511aa2a2c214837501fe0b1c416805b00e61a941de8023011a230431b8c8507e2252c4478002805b2bc40078aeb15ce00bc00985af022a2bbc57483710001005e70280051a9e16a40158ae7017e003c70d847b0b42167457580130b5e04942528ae5029605a400b8d3b1a06002c409800719e608745358979052a15ec017811515de2bc41d18ee704d200b40078aeb05c62ba2016cae915161c4c21382ad11aa032415e8057074a2512014c0c7039d009e41680fe804b288c013842902b620b402d84e70d99008e0028aeb08a600cc023894d03aa109c0cb400f8b5e00f42d48ae50e8e02bc002803d15ca16a45748e0508321d1c573802f002604547738aef15e228bc681802b1a7609a40038d4f09c2003c095812703b6237c286804b098e0594075811f013603ec67980bf0172395439c82d3026224240b48c851af63a5406b892b020a1a04037842902b620b402d810102aa233c4a981e30d3e2a2c70c400f800a16a4573802f00260454577803d15ca2bc457484e1084e381420c8ee71a0600ac69d8269003a353c06a81110dda02c4252847f03ba0274258800f111603ec08782ff003600d41af8a8b19e6))) (q (q (ReplayFast.packedGroup 5 0x109c0018ae3111e030c0a6811f001e0dac57584c9007e059c0838284802b09140e789f9002a2bac01f863c8037159c39a400f800a16a40108ae7003a004c000810901222bc4252802b010611fc5068aef04d206bc08f806915161cfa006cae9001700142d4802115ce00740098001021202445778af10232002c0ef82451371002e00285a900422b9c00e8013000204240488af1094a00ac2d7808308fe283474a8aef023213847738d3b0006320c4e1821b15c6353c5758e1902ce31bc0318cf3041207cc006800500062b8c573801d0026000404185a90042059c213826902da1d4400581dd0cbe159c51a400b800a2b9c00e80130002020c0a1816f00062b8c134804f0d22002c058400d9af625ec06c804912ba003c702869e801700dc0ed802880032b9c2d48021002600740008aef023616ba000c00115d2138457840018b5e00142d4800d003e002c7358023004a2b941348ae7014e06d43a5826104e600ac2d0859d1a0a004c08984a515e22ba470280010072386400d83590fde2adc05d812f0d75009657380b70142013c0814023800a2b9c05b80a1009e029c6bd81b5004200ac69d80031906270c10d8269012a02f40688af11dce076c0e7811f0232216c5728a811caa28bc4bc899f022e25ec0468e9501f6177c702815c803f00145758445001a002c2d48ae91516109c2ce82e3003e2bac574800d00022bc200fcaf109c2007c2d4802100262b9c00e80950122234a00fc5a1000a3b9c57881b515d62ba416380f9003e11cc70d8e0515ce029c6bd802b1a76000c64189c304362a044bc897b08f60e8c77e8d4f0c92017c7358025010e39540478085004607946b288c1016a0a3c2fb807f01a6234474a882c804b00145748aeb15ca2bc41638ae7014e35ec0158d3b0006320c4e1821b150225e44bd8efd04d21d1c571888f1a060d0c70d805f1c0a39ac0da8021000e353c2a3822f0e62013419b81cf0d7a149c0738cf301ae023404481c51caa24ac0f685d7129601140a388cf1ce60b042e78060804700145748023000a2ba409080a508be18dc117873080470b3439881cf0c6e080a00fc005058e00ac134801f01021a142a389df012e01c4036858108c5003657885af000a008c2d48025145e2b9c05b80a1009e0084009811500062b8c447800d06ea00ac00a80a3012601ec00580a71af634ec64189c3043609a46a78ae91c0a109c3a38e95137238640138005015e28bc0278ae3005a130c3548570805b16943398af2804f31bc063874919e611cc0338063120e07cc06c830912f601240544025800a0dd457589f915d1008e0028269036a16bc0158d050126) (ReplayFast.packedGroup 4 0x23470c85af0151003657580071caa2a3c574400795d216bc002800d1d2a16a40108ae7003a004c000810901222bbc2ce842715ca2bc41d18efd005634ec0018c831386086c54089791a9e1924571888f1a063b9c2528269000e020c23f816f02862834007816d098635ec637899f12f6075c2ef801503b600cc39a80d10cde197c25885a1034e0324086836b12da07840088cf31aca03340718016802b00140068e950b520084573801d00260004084809115ca2bc4252802b010611fc506800315c6003c0b68d7b02de050c2618c6f000e353c69d8c831502192468181d71386086c4bc897b084e3b9c5778269002a0d845b58245023e0dac26481070032298c0b04015800a00ac69d80031906270c10d800d150225e40098ae30b522b9c007816d1af625ec4cf80071a9e1924681801d0002020c0b78143098631bc0eb85df004204240488af1094a11fc5068e9515de09a41d18efd1dce13844dc84c71c321fec4ae84b1002e01444ab400f800a16a40108ae7003a004c000810901222bbc57282690e8e2bc40018ae3111e030c252814d09c2003c0028ae7003a004c00080830b5200840018ae304d2076c068806b0cbe006a007c13d0162183400a800515ce00742d48013000204242528ae515e200840488aef04d21d1c041847f141a)) (q (ReplayFast.packedGroup 2 0x4c573800102e205b4002800b15d100160078ae8800300040058ae8800300146bd80071caa16a40108ae7003a004c00081090122030c0a6802b1a76000c64189c304362b8c5728a81111e25e44cf897b0e8e00343098a2f007e103c0e9862915d238141b080110b4a0022008c181018a0acc4dc87391d2a) (ReplayFast.packedGroup 0 0x315c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004001000000020000000000008000000088000000860100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004001000000020000000000008000000088000000860100004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004001000000020000000000008000000088000000860100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 54, 59, 87, 91, 123, 173, 204, 218, 230, 235] 0x84004001000000020000000000008000000088000000860100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
