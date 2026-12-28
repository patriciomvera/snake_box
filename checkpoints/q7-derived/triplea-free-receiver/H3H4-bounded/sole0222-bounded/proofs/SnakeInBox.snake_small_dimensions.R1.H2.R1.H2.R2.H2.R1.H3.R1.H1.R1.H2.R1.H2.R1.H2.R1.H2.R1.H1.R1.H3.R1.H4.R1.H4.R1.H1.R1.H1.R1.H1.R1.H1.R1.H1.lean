import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19a32462845)) (.fork (leaf 0xd219c31827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e434859) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622bc5588f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e234464851)) (.fork (leaf 0xfe1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a29444885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c230450899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23a43c869)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c236464899)) (.fork (leaf 0x1ea1f43a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc58871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1131c7)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xa213424845)) (.fork (leaf 0x1822c454891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19226444887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb7d68236)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x15a29451885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x9211404805)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc357f2fc)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237450861)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x15229c14827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc36869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16e2a453827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d232454889)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc057923a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17626c4581b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10817b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1aa34c2a853)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1e43a855) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x42004)) (.fork (leaf 0x1622a452829) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c888)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x12622c42883) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc788ef)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xf21dc3a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc6d8630a)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa33462885)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e25c43817) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc21741081d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b634c49853)) (.fork (leaf 0x10416f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x134838))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a884)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd618c2582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19231444885)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f236464899)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf3)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbe57523a)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2364688c9)) (.fork (leaf 0xf21c434849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf21a42c849)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b2d4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1a2334648c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x9a11406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a25449885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4581300)) (leaf 0x20230458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434867) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e29c51827) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e25c47887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb6d662ca)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1822f4588ad)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x109145) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762ac5182b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11e88c)) (leaf 0x2023045f841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1181fb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ca38c32863)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x5b036)) (.fork (leaf 0x1d22c454829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbbd702de)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14621441803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0559232)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca32462885)) (.fork (leaf 0xde19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346584b)) (.fork (leaf 0xf61ac3184b) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225444885)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23846c859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6604c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b474871)) (.fork (leaf 0x19a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11d80a)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d2324638c5)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc216428849)) (leaf 0x1e230458891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb85692d0)) (leaf 0x1fa3045e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23c474869)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec5e8bb)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45582d) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225449885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc3d802fe)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x20238450861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da2b43682d)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc34851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x18e23c43883) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb5d642c6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1622b4548a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103145) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a625449883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b634c2d853)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21d432835) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xbb56f238)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2a452885) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161e9)) (.fork (leaf 0x11621441803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x119802)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc7d8830e)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x19a31442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xccd92242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d474879)) (.fork (leaf 0x114197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c50861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1c228430821)) (.fork (leaf 0x17e2bc5388f) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x19a31446885)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422444788d) (leaf 0x11e635468))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbf57723a)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1d21e438869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718a5)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc21742884d)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xba56d2d8)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f23a464869)) (.fork (leaf 0x12621c42883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b46e8cd)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd212414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc5d84306)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822c456891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b235c69897)) (.fork (leaf 0x1e21c436851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13222443885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11b886)) (leaf 0x1fa2f45d83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15229451885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23a472869)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc257d23c)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1d638c35863)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23bc74871)) (.fork (leaf 0x15626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x113183) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3a06c0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1161f7)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc958b240)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1aa32462885)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fe3bc3f86f)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23846c899)) (.fork (leaf 0xea1942a835) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422805) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a23445885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1151c7)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231c24847)) (leaf 0x1e2304588a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1be35c69897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb8569236)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15a29451825) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1822fc5e8bb)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc3d8023c)) (leaf 0x2023045e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x19e32463847)) (.fork (leaf 0xe21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234450861)) (.fork (leaf 0xfe1f43d83b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc36851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2a453827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb55632c4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1c236450899)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x102145) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1822fc58841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21a424829) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ae34c2b853)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1e43a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4c018)) (.fork (leaf 0x1d22a452829) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xbad6e238)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1101e9)) (.fork (leaf 0x14622c42883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3846e85d)) (.fork (leaf 0xf21dc3a859) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca33462885)) (.fork (leaf 0xce18c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4748d9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6c861)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18228420821)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb3d60234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004804) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15a29446885)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1e43b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234458871)) (.fork (leaf 0x19e23c4580f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xbed7623a)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [16, 32, 80, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [2, 8, 12, 20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434829) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x10117b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a32c2684b)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023f4708c1)) (.fork (leaf 0x1d22a453829) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15226448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f23a46c8c9)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x105177) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x19216424809) (leaf 0x11e21c07807)) (.fork (leaf 0x17a2b45582d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc4d82302)) (leaf 0x20230450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ce32463887)) (.fork (leaf 0xd219c24829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22844c889) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x18e29c47887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3b45e8ad)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12c828))) (.fork (.fork (leaf 0x10c145) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac4582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc1d7c23c)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19e3346584b)) (.fork (leaf 0xf61b435863) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ce38c33863)) (leaf 0x16e2cc51893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5d03a)) (.fork (leaf 0x1d22a444829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xbc571238)) (leaf 0x1fe3045f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3043085109211421841802) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21d434859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1141f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19231442845)) (.fork (leaf 0xde19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x820f41081d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae34c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61ac3182b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15229444885)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23644c859)) (.fork (leaf 0x102175) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11d88a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d2364648c5)) (.fork (leaf 0xd219424829) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe21a428849)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622a453829) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13222442809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023f4608bd)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc458123c)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51887) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e25c47887) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb65652c8)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1e23a4588a9)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x107145) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e80c)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23643c859)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x54028)) (.fork (leaf 0x1622a444829) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15623c4688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xbbd70238)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b452885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14624c42883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3746685d)) (.fork (leaf 0xf21dc34859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c49817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237468861)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1c628c31823)) (.fork (leaf 0x1de2bc5388f) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb45612c0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b23244c889)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a22844888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbfd7823a)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe21b42884d)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1e43a865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11c808)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a454869)) (.fork (leaf 0x14621c42883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023e4788e9)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10c177) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225442815) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6585308)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15226444887) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb7567236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3d45e8b5)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5209404805)) (.fork (leaf 0x1622b4558a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1b63346588b)) (.fork (leaf 0xf61bc35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844c891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21d434865)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2384688c9)) (.fork (leaf 0x1de1c437867) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15a29442825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x115183) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6a0cc0a813)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1181f7)) (.fork (leaf 0x13225c43817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xc9d8c240)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2200ac015018b0c6c062c321018b007c062c327018b0bbc062cc69018b3114062cc4f018b319c062cc53018b2f84062cbf3018b300c062cc13018b30a4062cc3f018b308c062cc25018b3064062cc11018b3004062cbf1018b2f7c062cbd7018b031455a401f803e0ca61938c14803f007c194c2ef1809007e190801f803e2fd2190c31b06430cac5f2431b86360c861758bce8637060c18dc3291779060e00d818386422e8a00dcb9b00370b945ce4015802a006e6228c50802b005400dc32b0037007c00dc32700370bbc00dc2eb00370c8400dcc410037310c00dcc2f003730c400dc18300372f3c00dcbe500372fd400dcc050037305400dcc27003730a400dcc1b0037304c00dcc0300372fcc00dcbe100372f3400dc01b06372e8c18dcbb706372ec418dc6111565006e5cd801b80362e720c1c32903070c840c1cbbb03072ef40c1cbb103072e8c0c1c1831739005618d8015864e00561778015803e0056195801585d6005619480158642005618780159856005661680159832005660a8015980a00565fa801597c600565f2801597ae00565e78015977600565de8015975e00565d28015802a0cb65c38b8c86570bac195c32d17a10bae5e282eb85d62f1a18dc32706370c6c60b432798120c9e0018c0a86370bbc18dc31b180d0bbe5fc82ef85de2fea18dc01f06370c6c5fb401f8662007e196801f97ce007e5f4801f97ae007e5e8801f978a007e00f8bc686370c6c193c33117d50c6e193831b86362f52193c32b064f0c9c5e1432b865e0cae1958bac865f0ccc197c32f17310cce78f83339e3a2e12198c31b06630cb45e9431b864e0c6e18d8bc0864f0cac193c32717550cae197832b86562e5a197cf1d065f3c6c5c1432d86360cb61948bbe86370c9c18dc31b17510c9e1958327864e2e52195cf1b06573c645c0432986360ca61908ba686370c9c18dc31b17250c9e78c83279e2e2dfa190c31b06430c3c5c8431b9e2e0c6e78a8b7c861f3c54187cf1316f50c36774830d958e3b9a005c00b1bc90c2e0058de28613002c6f043078016377a182cddd00172afc6ed40098012002e59e800a86070024181cb3b0015001e00480079672002a002c005000f2cd400342ff800a0bfe599800685f7001417dcb31000d0bd600482f5961e002a001c00500072c0400340018002000e57d800285e70004179caf900050bc600082f195ee000a177c00105df2bd400142eb80020bae577800285cb0004172caeb00050b8e56482e395822b62170cac705c32afc56b42df95820b7e5648ad485bb2afc16ecac715a50b6e4c3800a85b3261400542d79306002a166c98100150b2e4bf800a858b25ec00542bf92f2002a15ec97700150aee4a2800a856b250c00542b19282002a155c93f00150a4e49d800a851f24dc005428d926a002a145c92f00150a26495800a850f24a40054279924e002a13bc925001509d6490800a84e7247c0054271801609c648d800884af002c12bc91900110956471800684a7237c003425191b6001a127c8d7000d093646980068497234400342499152001a123c8a7000d091645280068487228c00342419142001a11fc89f000d08f644e80068477226c00342399132001a11bc895000d08d644980068467223c00342319116001a117c007045f2224002422d800e08b644380048457001c115c885000908a6003822991060012113c865000508964308002842f217c00142158e0e000a107c6570015082e32a800a840b194400541eb8c9e002a0f4c64d0015078e325800a83c3192400541dd8c8e002a0ecc6450015075e2f1800683ab177c00341d38bba001a0e7c5db000d07362ec80068397175c00341c38baa001a0e0c5d3000d06fe2e88006837b173400141bb8b7e000a0dcc5bd000506de2dd8002836b16e4001419b8b6e000a0cac5b50005064e2d980028323166c001418f8b32000a0c6c5970005062e2ca80028313164c00141878b22000a0c1c58f00050606224800882ff111c004417b888600220bcc441001105de21f800882cb10f4004415f887600220adc4390011054e2048008829f101c0044137880a002209ac403001104a62008008823b0ff4004411787f60022086c3f3001104261f88008820f0fbc004410587da0022081c3eb001104061f4800881ff0f9c00440fd87ca002207dc00901f70f8c00540f9801203e61f0800a81ef002407bc3dd001503ae00480eb87b6002a074c00901d30f6400540e786ea0012072c3710009038e1b7800481c30da400240df8696001206ec349000903261a38004817b0d0c00240bb867e001205bc33b000902ce19c8004815b0cd400240a786660012052c005014b0cbc00340a1800a0286196800681270c2c000409186120002047c30700010236182800081170c0c0004089837e0002043c1bd000102160dd8000810706e40004081836e000203fc109001101f6083800880f70414004407982060022036c1010011019e07f800880c303f4004405f81f6002202ec0f90011016e074800080b3039c000405781ca000202ac0e10001013e06e8000808f02440024037811e001201ac089000900ce043800480630214002402f80fe0002016c061000100ae02f800080530174000401f80b6000200ec0570001006e01a8000803300c40004013805a0002008c02b0001) (ReplayFast.packedGroup 6 0x189c559433980620ce601b833986722aca28ac87d1589087e10f8ab88a27141456545018cce2ada27fc11b034d13f638f84fd8e4613f655b84f98236069a27acab709eb04ac27ac12f09eb2ac4277c5a30d790c4e5628313862613a615b82f889cf2b34273c27d09cb133c1d044e3834e138e0d884e380ce138e0b282e089c3033c55a44df88c2069a26ec27d09bb09fc26ecacd09bb2aec26eca251515134e56684d3944a134e3d584d3952e2a2a176c2ed158513264d784c9935a0b8a10ec21d1571131e4da84c7936e0b8a1f4c68707d1131655e84c5955e131638f87ec82d32adc0b4c42b02d1130e3ff858289830c5425044bb8da21e32258c45f0941129e0b48ab6891f111c25441118222123e093844687372ae41cdc39b0ee5122e130848b88be069a10dc21b157100960128ab085a32b14168cac305a32004168447d88fa39ba23fc47d1ce10c0e1818ebc88fb39a423ec2ff1cd50c0e75b830386063ae2204c6d1081111ee13e847b957211ee13e847b850a11ee55d847b8e4e1dc221ac4351d0511d621a8e8488e70ee4239c55b0949119e7488467873e3a4a231ced708c7121476c444b8e4605c207fc4a101ff129407fc0ff088d0dee1bd833c84cf099c22043f9800e0fe2224c0e705b9111e23c844788e20b82222c7ab0fe9110e3c58aba8447088c55c4441896607da21fcacd087f158421fc41b087f11e4170416b82d62ada21ec317079d10ee3ca843b8f4e1fd221ccacd087302ec21cc0bd0ac9076e55d81db9572076e39c81da82ab1a440aac155157110de474843791de0b7a21ace7d086b001473f4431956e10c62d184318cba1b12213c6410fd90ec636c83b0884709f4159442182b610860bd81ae883f057c20fc17f035d106e2b0841b82ee159220ac8f10823269c533440d956e1036088840d827605c2121c24904871804121c243081b2ae4206c27d08172a2456644098d960b8a203c09d080f17ac203c0cf080b01bc5584403863a0f2a200c0690803018c56743fd800e0ff64cb83fc84a32b34128ca8504a30944545405d956e01760b3805d82d2017602e83ff829e0b821fec80b12610fb621483ec87f726a41fdc46315890fde0b283f782f612a21fac0f315690fce25483f3965e128a1f8c1bf05bd0fbe47c82de87db0c7425143eb85be0fae39583eb8bea1dc21cdc39b07d31a3c17143e788be12821f2c58b15610f8e21583e3885a0f8e55b83e18b5a1af21efc4b307bf12e453743dd8cd60f7632c82e287b70e041e741338266069a1ecc51507b328cc56643d795760f5e51683d78c661e2a1e9cab507a723cc1e9c8f107a7034c1e0c07515890ede2b38acc87631b741d8c17d07630b8c1d8c30305c10e961ad83a586aa0b72024cab30093010c024c049074b2ac41d1c5eb0c390e862b28acc87372ae41cdc68707371ca43b94399957a0e6619f87ec871f03c41c7c0f507171fb455e438781e22af21bccf111e4100060008e4a86eb000472443738002391a190c3211a650dc61908d3086df0c84697436d864234b21b5c3211a55005600a8cc0818303046564369818232aa1afc0c119510d760608ca685e30bc4644435985e2321a1abc2f119090d4e1788c82803f007c63c431b863631820c1c18318710d460c18c36865b0cb460f4327864e303a177c2ef17fd03160628bee86530ca45ee42eb85d62f2a00dc01b17410c3e1878b8e869f0c3c5c6434d9e262de21a5cac1103d0d26560857a868f2b1c2934345958e13a2168cabf05a10b3e55f82ce83b72b1c0ed434395620d0e010834395b6008a1a0c493068315441ea433f8c862aca19dc7f515790ce62d183398b5e009e0138ab0866f133c55c422184422ae20b8c171156d0cd604e833581320cd630e83358b4a2ac2199c3cb066702ec1e743318d120cc634982e2865f2894535432b88ee0cae23f82e080033904000c0011c850c86692832185e6349a00fc31b003f319400fc01f06410c6e0c1831b86360caa00fc31b003f007c61f4183865a060e0c18c208637060c18dc31b18490cb660c832d9836027655a809d813a0cb6558832d8bde2aca195cc3b06573114626418383060cae1938c108307060c195c2ef1801060e062818383062fc2062c329018b03145ef432997ae0ca65ec807780ee2ad200ac0c1002b005465740c19942030617a8ca2802b0054060c01f01830c6c060cc9d0183323c060cc4501830304194cc4f065330f4194cc3f065330c4194cc230653306c194c60f1565030617880c1802a030606280c18306030617780c18636030619380c1993a030662280c1993e030664480c198d6030663c80c198c6030619480c197be03065f880c181820cae600832b98223092060c0c50183060c060c2ef01830c9c060cc8d0183318c060cc650183314c060cc4d018330ec060c32901832f7c060cbf101833004060cc1101833084060cc190183030455a432998a60ca6646832997ae0ca60618ab4802b0bc400ac01519150bc663e82f185e231fa00ac015065331ac63d4321988a313a00fc31b003f007c614431b86360c861938c1286370c6c190c2ef18050c6e0c1831b86422fca00ac0c50029060e062818386362f82062c0c503070bac5e640c58306031600d80c5861e03165db80c5977203165d780c5976203165d080c5971a03165c380c595c6)) (q (ReplayFast.packedGroup 6 0xbc65c382f195ba2e2200fc2f1003f31ac00f4635957618d66d586358f3a36b2317cabb0c5f18bc31acacd0c6b36ec31ac7bf1b7118be6dd862f850a36e2313ce5f0c4f0bec730461b956a186e744861b870a3a1a309ceaf0c27001c75846119d8218462168ebe8c1b3b1c306c0091d91182e77e860b9dfe180e5178aba8bff3bac2ffcacb0bff12e477645e19de2178677985e18bc2136e26d8acc8bc3178456545f3870617ce1c28a6a8bdf0b842f7c4470bdf104c25144d78bca0b7a0dac447076d06260da818983122b42067c07509ad02b655a80ad81a602b606780ad95fa02b61e580ad879e02b619980ad815a17be07282dc8bc700ec56745db829a176e0a18ace8af7379c2bdc8011bd114066fa85019bee140640e850190262b4216cc0f5159509a629f84a684c314041f141518ee22ae207acab501eb09a407ac15101eb03d4130c2cd04c3098416cc2d90af70b142bdca6b0af70e142bdc3d10af709942bd45979576165e31685978e62110a2bdcab50af70b142bdc31d0af72b0c2bdc3250af70b6c2bdc5990af70b6c2bdc2c50af70c942bdc3170af70c742bdcac30af72ad42bdc2d90af729ac2bdc3850af7165c2bdc0e50af713842bdcafd0af715ec2edc5db0bc7026455845db958a176e3ff85db8b92215a2bdc2c50af70b642bdca6f0af712e42bdc57b0bb713942edc09f0ba30b742e8c0dd0a19139624c81aa859b2ad4166c31d059b2b0c166c317059b2b14166c325059b0b14166c2db059b09bc166c2cd09cb2ac4272c7ff09cb215c272c07709cb1724272c57b09cb117c0d542cd956a0b3613782cd95760b3636882cc86cb2aec1b2c7a70ba10b362bd85da82a313940a8cab302a30f0c0a8c36502a30ef40a8c31d02a32b0c0a8c31702a32b140a8c32502a309a40a8c2c502a30b340a8c2db02a30b640a8c00902a32ad40a8cabb02a31b440a8c6dd02a31dec0a8c59902a1106600282de82a32ad40a8cac302a30f7c0a8c26502a3162c0a8c1b102a32ac40a8c11302a304b40a8c7ff02a316940a8c2e102a320ac0a8c41902a3054428445dd8a12177626785b48bab091c16f44e58baa13962ee84e48bc33bc42f0c4d11de5139655e84e5956a13961e184e5876613961de84e5863a139656184e5862e139619284e5858a139616d84e58b32139613284e48bbf04542efc131088d139629984e5956a13962cb84e589c2139657e84e5957613961d284e58f4e13963d584e581ce139655c84e589ca2b322eec5d50bbb2ad42eec3c30bbb097c2eec7d7054d176e22f85648bab09a42eac2d90bab17542214597956a165e562859781a6165e06a859780ee165e57285968bb33c2478545d7899e14222eacab50bab0f0c2eac3bd0bab0c742eacac30bab0c942eac2c50bab0b6c2eac5d30bab16642eacab50bab034c2eacb0301ad174e05a85d3817e0e922e8c7270885152639385488497092c16f4151899605422e6c04705b904f63108ab2827304f409cc139159d16ae2e68aca89af11b40d5415189ae16aa09fc13f02a30544170451586321452134cabb04d309a42e8c797157907e604b81f981aa07e602381f88b9f04640d74269956a09a607a826984d2173e3f082a68b9b12cc28145cb88be06ba2e1c12b0b8701bc0d845c1985e17063018c30822f129408bc117094116fe66185bf8d2233122dec68d15a115962b281ae8b3301d42cc442d885a2b2a2ddcae501a516e656285b990aa16e65b488528b6f0ddc2dbc37d05b9160e2c18ab08b3b02742cec0990b3b2acc2cecab10b3b17f42cec59d0c4116d656685b589b616aa2d9c2eb0651162e55a858b80de162a2d5ca8b159916861b083ca8b3f04640ff459b9bce166e4068de88b332b142ccc0770b3301bc2cbc8570b2f1ffc558457d870615f61c2857d96be29c22bcc57d0af1165647a859591d609b22c9c19d0949161604b8585813e1572136c5f504db180416f4261956a0986130826d85b209b6488826d922a09b6162826d94d609b6489826d85b609b613685859576161636885858dba16162c88585835616160d8858588c2161609585858b0a15e22c8c0770b2301d42bc458f80e2162e04c84e08b0b15f4558458188be06aa130c2610b031904559457d958a15f65a6885a8af71b7455d4261957a0986130857b957a15ee58682a68af321545624577950e2b322bac099156115ce55a8573812e15ce05a80d48ae3187c559456f956e15be334856f8b521af22b6c4a50adb12842b6c1770adb045c17045678972159e2598a6c86032b14180c2fd06032ba4180456595ce06aa2afc7ab157515761c6855d87260b722acc7731571153e037854f822a069a079c7f501e71fe4079c0f305650f8e21483e387c62b0a19fc33f0a9f0e0c06a4549957215263d387728a7f052429fc13b05c114e655e8539867e1fca29bc8390a6f210c56845338f5a2aea024c61d00930124299c5b115850a561c184e0850b0a1414ac2950a672af4299c7b5157114ae03a80ce8a5322c4294c8bb05bd14164668504828f2af40a3c0f1028f096c15341418282051e0a38ace8a4f1e4c292c7ab0fe5136e26d852593ea2ae217cc2f91589055e0ab82e08a472ad4291c06f0a470e0c06745218b5a1afa28fc51b0a3f2b8401344db89b62b2a28dcab10a3700c428dc0370045036606c8ab48a33) (ReplayFast.packedGroup 6 0x546794357802a33c218dc31b06ad03160628c48886b10d474e46a9886a3a5a062c0c51869030606280c08c173bec305430d9dc60c32181cea7060511d672b8474800338fc00046359c7a00021bace3b06e918be71c837486e738dc1b946279c6a0dca005cdd700150c2e6e9830a8613373c18443079b960c1a182cdc90609186e6d486348c27369431746119b4618ba1b8cda106e118366cf837086df366c1b7436d9b320db22ffcd870da917866c086d88b6735f436e447f9af21baa23ecd750dd90c86690832086d7348c19043699a3a0daa196cd1906590c9e68a832685df3444177435f99320da21aecc9706bd0d66649835c86af31dc1ac435398e60d5a0c1cc6f06a503060c180c086a30d44060401b803616ca1bccf0d06f10c362f0830d861a17fa181c60d06071844181c30308fb3ab4309447588ea1ac221ac4350c3511d623f8474886b11f421a447f88fe39ea23ec47d1cf111fe354847e88fb189c23e46a99cba1ad2313ce5b0c4d18d636586a88c5f1b3435d43718da21b1a1b7c6e70dc50db631a862e86430c84356436b86e21b7a196c36f0dc10c9e1b686ee85df0dac37940c5865a031619380c5818a0bba1b1c3630f6b195c56140f381e61d822eec5dd15951a2633e86888a47190c29142958c860a5219fc33f156901260248ab286ff11741bf414982922ada245c66709151a4e4ce86928f6316b455944f5823213d2293c527157914e607885388afb15f42f9443b88762af2213c42715790dee17d837a8f5f10b44b84189842a0622281c50315950e1e1c38ab48837106c566403985ca00e2085c2f50215086610c8ab88ac31584566478f8f1e2aea388c7f315790bce17987108f4b1fdc55e479d8fe22af23c8c7ef15791e163c28aba8f0f1e1c55d47898f122aea3c6c5031595008e0118ab082df05bc55b416d82da2ada0b3c167156d1db63b68ab88f171e3455d47758eea2ae23b9c77315710d1626883448eff21645624771800a23923b7c00913111dae4178ac28ac7158c56645698ad22b323b4c85715891d9e42d8ac48ecb20d45614763800e24c2154c2a915791d861578abc8d871b0c55b450b8a162b2a284c50915950a9e1538abc855b0ab455e46bf8d7e2ada362c6c5156d1af635e8ab68d831b0455b458d8b1a2ac22c4c5891561034e0698ab48c3b187455946258c4a2aca06ac0d51569035e06b8ab485fb0bf4562433d85f60cf2068c0d11569188e3118ab280430084558475f90662b0a3aec82d15851d2e4188ac28e8320ac56143b1830a0ec239ec45b034d1ce60e487398e722ae239dcabb0e7707a439dc1eb0f191cb612c872d8256069a1bfc37f0a811cae18b84a08e53169c559470f90a22b121ecc3d915751c364af870d92a20b8a385c2fb112d1c2613e870795761c165128acc89b72b2c26dc4cf0a0d134626884da8e072adc381c42b02cd1c061bf86f5862e0f2a00dc01b17691bce69a8d388ddf34d469d46ed9b12362a375cd891b1918d631a8dae8dcf18d46d8462f8c5e36f2371c62f1b7d1b8669a8d3c8dbf34d469f46dd9b12363a36ccd891b211b566c48d928da318d46d946cd8c6a36d2365c6351b6d1b1e3178dc08d7718bc6e146278c4e399235ac6271ccd186e30d8e8c8d63186c74746138c263ad2308c6111d8918363068ecc8d5b34d46a046a98c5e3712305c60b1e01007e00f8cbe8bff17fc77745e18bc23bd200ac01519b11a6e38f84a087c30f8455b4149882e05260a4816e8d2f268c1e04123821e048e09182e089a31344565469580ee1a5603a869580de1a56562869595621a563ff869591e221420d4c99f0353266c0d4c3c103511a4e4cf869393361a4e1e081a68d2301bc2714689900a1a264cc89308cff01d433fc46d034d19ee337867b8cce19ee558867b80de04ca339c09f03f919b63378ab08a0f141c56546638d02198e33282e2891719cc245c66f091710142454659956e196635f865983b21af232bc8cd1565195639186bc8ca7048455846518b462ac2327c3e90c9f0b8c327c65d0d810aae15582e28c9b2adc326c1670c9b048c02e464b93362b12201c0f10805192645684368397072c2214647839a191e0e984428c8b2ae4322c7370c8b17d43b8463b888218ee03081fc8c7313bc55b4637812e0b721fec67507f9161e2c38ab084ff09fc31bc7c11571188656586218866140a30fc66d0c3f199c0fb457391e215ce54a8a6a870f03841c3c0e501ad0d3e559834f8c420d3e30f834f813a0d3e1fa84e0869b2aa41c3432995860ca655a83298b160ca603a832995620ca656283298ffe0ca62d28832861f2ad4187c573061f035405fc0bf05b90bc61f4877285d7157456640c1988a312a00ac015003f030400fc01f05d7060c175c32d05d70c9c175c2ef05d70314175c32905d70bac178c01b05e32ed4178cbb105e30bc4187cab7061f0c3c1a6cab1069b01145d7430f803e0c3e0c1830f865a0c3e193830f85de0c3e062830f86520c3e175830f80360c3e5da830f97620c3e559830f8b4e2eba178c01f05e3060c178c32d05e30c9c178c2ef05e30314178c32905e30bac178c01b05e32ed4178cbb105e32ebc178c5af1565007e00f82f186360bc66228c4a803f007c178cc9b05e30d64178cc6b18ed006e00d82f1861e0bc61a682f196ee0bc65ba82f1869e))) (q (q (ReplayFast.packedGroup 6 0x23fc16f409b956e026e08f809b956a026e1c1809b8c86026e1ec809b826e026e145809b9596026e04d81978de2065e3e781978cfe065e5628197832e084e561821386c2084e21985aa832f2ad40cbc7ff032f1fec0cbcab1032f2b940cbc0d3032f06c40cbc0e7032f1b2c0cbcabb032f165c0cbc2ff032f0ec40cbc48d05bd026e320809b8c86026e09b809b9596026e0cb809b8136084e5668213953e084e55a8213956e084e21582138316084e3db821384262ae204dc5110137190404dc643013704dc04dcacb01372adc04dc11f01372ad404dc38301371b7404dcac301371b8404dc6890137026c377cab10ddf19dc377c7ff0ddf19fc56246e1956a1b8604a86e180621b8655886e181a61b863ff83c08dbb190436ec6430dbb2b2c36ecab50dbb0e0c0db4197956e065e08f8197956a065e1c1819788be065e215819788de065e36a81978942065e25481978cee065e0bf81978826065e0cb86dd86461b7618886dd81061b7655886dd82e21b7606986dd812a1b7604d86dd80761b7607386dd80561b761d286dd85ba1b7656786dd872a0f4236ccabb0db30ec43c546b581c60b721d5ce05075738041d5c6b50755198e2ae83d088df069c237c67f08df01bc237cac508df2ac4237c7ff08df2b0c237c31d08df10bc25041378c8204de55a8137870604de3218137826e11be565846f88de198e30b866386c6198e1e886638cc61b6656686d98dfa1b6655b86d9823e1b6637786d98dc21b66215816e8cc7161455a46158dce2ae2237c66308df2adc237c13708df2b2c237c64108df11bc30ac6fd0c2b047c30acab50c2b0e0c30ac6430c2b1b7430acac30c2b0d2c30ac1a70c2b01bc30ac6150db32ac436cc9490db11bbe3d58aba8dbb2ad436ec383036d1aee1d886ec8cc72b2c331c1370cc711bc331c6fd0cc72adc331c11f0cc72ad4331c42b0cc71b54331c41f0cc7104c0b7461580de185603a8615958a18565588615931a198a09bc1370c2b2b2c30ac3630c2b2adc30ac42b0b5512363198788875738541d5ce110757389c1d5ce23075718bc1d5c627075739541d5ce5307571aec1d5c6a907573a8c1814137956e04de5658137885604da1a5c7b9156904de55a8137826e0d2e55c818b956e062e08f818b88be062e36a818b82fe1b9a09bc641026f190c09bcab5026f062c09bc7b7026f2b2c09bc1370697084c1a5ca9f06972b341a5c511069716ac1a5c097074908ce11982de84272adc109c11f04272ad4109c0f3042705bc109c21306970d2c1d5c6d50757057c1d5c13f07571b741d5c72715750d2e109834b82fe0d2e09f834b95760d2e39386dc826f2b2c09bcab7026f047c09bc383026f0f6409bc3e7026f117c09bc1b7026f0c9409bc317026f1b5409bc4a9026f2b0c09bc729026f05fc09bc3ab026f185409bc5fd026f180409bc741026f1d7c09bc277026f0a3c09bc225026f1ebc09bc975026f123409bc34b026f04dc377c2e10ddf05f437747b7956e1ede08f87b78f6e1f063df87c18dce2ae23dfc7a715751b9e3738ab68f771324566476f8a6e1dba3dcc5150f7321c43dcc3c101591ede28787b7959a1ede3d58aba8ed30c5c05647298ed21ca62cc87298df6069a379c7a915751bbe55d86ed8e4e1e2a209c06708270b84209c4130ddb053c25446d5835e1b560d986d58cee10121d5cab707571b541d5c6eb075705b41d5c5a50757053c1d5cab107570b841d5cae50757019c0d9418b956e062e0c583ab86c60eae56583ab885616aa0c5cab503171bc40c5cab70317047c0c5c45f0317069c0c5c06f03172ac40c5c681031719940c5c077031706bc0c5c6410317107c0c5c67f03170e0c0c5c64303172b2c0c5c42b031706dc0c5cac3031716940c5c3490317062c1d5c6e715710d264e4834993961d020dbc31d0b41062e55b818b9596062e215818b9562062e04e818b8942062e254818b863a062e192818b9586062e3b4818b8b4a062e1f2818b8ebe062e3a0818b831606de0db8349851e0d2611283498f5e0d264ba834987560d2624683498dd60d260e783498c020d261a486ed86961bb603e86ed826e0b82375c09d02791b9e29f816e84631c3c118c769046308c4373c24d05bd1b8e26885068dc3047c370c41f0dc314fc370c13f0dc32ae4370c7750dc31c9c55d46df80862ac236ec5590dbb134436ec1f50a111b662d287408dab027436ac04502791b4628886888d9b2adc366c44b0d9b2bb40b74045808a1b363948ab08d970254365c09b05b91b1e26c85068d131574342c3a507a118e61b38aca87ef0fdc31cc451035d182e559860b8b5a15c22bfcab70aff19d431c452f9bd637e21b6cdeb1bf90c161b6830488fb357423e42ef85de3522296cce119f513b66708d0086b332dc664418383060d62062c9550d11006e00d80c486a3006c1a840c180360302275c01b0c1512364828822875724142bf43a9946e1a12151c2a30755014e1d4805280a31234028431b89da13aa16ac52f05a90a76296829c8183030418d460b818231721a8c3510c1503160628c588c17031462f44758c163c12186cedd06190c0e1818ed4886b11d421a46bb88ea3a6a000ce2d000118d671686348d6b38ac31a46b19c0e386230dce071c35002e0058df28bff17fc30d46ad9aaa35b2190cd0b06410dae685836a802b) (ReplayFast.packedGroup 6 0x69c194c17f0653017c194c0eb065304b4194c40f05c10b3632182cd8c820b3655a82cd87060b362c582cd95620b362d682cd95960b3625982cd87b20b3621682cd81d60b3611f82cd80ee0b360b582cd8b120b3626182cd8bda0b362f282cd81aa0b3620982cd8ba60b363c482cd859a0ca6105870c832319040c8c64303232ad40c8c38303232b2c0c8c1b703232b0c0c8c58b03232ac40c8cab7032316b40c8c4b303230f8c0c8c6bd03231b140c8c0eb032316840c8c23f032301dc0c8c16b03230644194c619065108fe55a823f870608fe321823f852a08fe069823f812e08fe04f84488323064411fc641047f190c11fcab5047f0e0c11fc1b7047f2b0c11fcac5047f162c11fcab1047f1ffc11fc5ad047f18fc11fc63d047f0f6411fc583047f162411fc4c3047f081411fc4e1047f1c3411fc98f047f166411fc70f047f14dc11fc83d047f295411fc68b047f1bcc11fc489047f2ae411fc33b047f091411fc23f0b77108c20545a18f2e2aea2cbcab50b2f0e0c2cbc4b30b2f148c2cbc0970b2f03542cbc04703f9151656185458b4a15163ff87408a470f2c291c3cf0a47038c1d244ff838a080226bcab509af025c26bc0d509af011c0fe44c3813a130e04c8582891b07140ff44898bda135a243c09f0ba103ae1aa80ea88df1ff43b1409588be0252018cab500630e0c018c64300630d84018cac300631694018c16b00630a54018c0d30063039c018c0310749104e1e884138a16104e074841389a2104e5668413816e102a164c75b05930264164c12105932c5c1014095956a02561c180958c86025604a82c98b162ac204ac2c9012b2b2c04ac0950827190c209c64108272ad4209c3830827101c209c1b708272b0c209c5a5082705ac209c295082702b4209c31708272b14209c7ff0827104c237c6f708df162c2c1441383e2069a17bc40f05ef107417042d5813e0b5628382d581ba0b72167cab7059f259c1f042c98c820b2632182c9956a0b261c182c995960b260db82c995860b2604a82c9880e0b2616482cf80de0b3e55882cf8b4a05aa164cab505930e0c164cacb05930254164c643059312cc164c3e305930a54164c0d3059300c4164c0e705930e943c6416b80ee05ae03a816b80de05aa0cbcac501eb03d4558416b8b0605ae3ff8ac4826f23ac09bc9a714e5047e56180f58b4a130a05bc901026d026e55b809b835e026e209816e812b1e8404ac095013719bc04dcab101372ad404dc64301370e0c2c540958c82025655a809587060256321809587b2025655b8095813602560038095959602562578095884a025604a80b7816e03d633b80f58cbe03d655880f5842603d655d80f5859e03d656680f5953e03d626480f58f5603d62da8508816f026c05bcab7016f2ad405bc469016f02dc07ac06f09fd02de55b80b7823e02de04d80b7959602de04a80b781ea02de56280b7884a02de25780b788d202de1fc80b7800e02de55880b78cca02da07ac67f156902de55880b78c8202de55a80b7870602de55480b78c8602de20380b787b202de4cd80b7901a02de55d80b782d602de28a80b785ee02de16480b7958602de2d280b7816e03d656680f5899203d63d580f589a603d62ee80f5957203d60cb80f593e203d205bc641016f2ad405bc383016f190c05bc3d9016f144405bc0b7059f03a4167c5d3059f0d94167c5d7157103a61e880e98a8a142a05bcac3016f190405bcab5016f0e0c05bc643016f0cfc05bc0d3016f02dc074c07701d31a24074c70f01d3000c074c8f501d323ac074c52901d30b7c074c0e90ebd0b261b082c985160b2628582c989a20b262a282c98f76134a0b5c99b02d72ad40b5c38302d716840b5c3cb02d70f3c0b5c33302d702b40b5cac302d70d8c0b5c35b02d7038c0b5c2dd02d701dc0b5c07502d70d2c0b5c5a502d71d7c0b5c13d02d7000c0b5c70f02d7091c0b5c8f502d723ac16f40e9848e04f204ac09b012b2adc04acacb012b109404ac4af012b190404ac11f012b2ad404ac383012b190c04ac3d9012b115c04ac3f9012b03a404ac677012b2ac404ac213012b0b2404ac0e7012b016404ac4a1012b0c4404ac323012b02540b5c3a502d70b74075c3d101d703742854095956e025655a8095812a03ae05880eb816a03ae27080eb86ca03ae00b80eb957203ae0a0816a81d31904074c64301d32ad4074c38301d32b2c074c1b701d3026c074c4af01d3115c074cab701d3047c074c42501d30fe4074c0eb01d303a4167c007059f11bc167c6d5059f0f9c167c4a9059f1cac167c1a7059f0c44167c325059f020c167c077059f01bc167cab1059f1994167c2cf05ab295416aca530e1d0b3e55d82cf87b20b3e24682cf959a0b3e26382cf8f560b3e24382cf8b6a0b3e24482cf8a160b3e16a82cf86b60b3a246c5430a1103d607a82e285170f44145cb25079d084e55a82138706084e32182138b760cfa0c5c5430317153410c409b8136062e0c582138cee084e2918ab080b30164109c0ab0d09062e55b818b9596062e215818b956a062e04d818b823e062e291818b88be062e0c582139562084e0d782139572084e3408213832e084e1d88aba827304e4109c5db05c10536023814d806a08620a1c069028704e40a1c2e1028705340a1c1430801065e55d819787b2065e3df86ec826f)) (q (ReplayFast.packedGroup 6 0x1b564038de8865f1e6419746d1882e0b82350c11903ed1a1603b86858b421382341c3e9157119965a886c48cc71cec171465f8f360cba328c17b05c1177655b85dd8d8a177635e85dd92ae0fa22edc5a10bb723c42e8c52b158916f65158aba85571cec155459790e2165a2ddca670b772d945384449958a112643784488b4323dc2d0cab50b2f0e04562458780de1cb20aac33102ab00240aa458185fe0b7a062c007018914c63cd8531944a29ba28ac7090a2b29bc28ac79b15751446054840a89d3071c10044d79322135e4d282e284ff09fc56644bb8d3a12ea1cbce91072f3a4c1cbc391072f0e5c16e44bb8d320b8a224c7ff0e1d104e4788ac4880f2adc203c6c3080f2d1c35f440588c22b121f7c76d07df074c3b942b99bce0ae615c8de887b328ac1ecc98f14dd0ea634585bc872b101c55a4347864a151219fcab9067f09b419fc2df067f1cdc3ba4329813a1872176c5a305db16b4176cab105db2b0c01ccac500730c5401c42cb959a0b2e142856084d32b0c134c31505d9049e56f8127824e09a213bc04504ef168c2534267885e099e18e83e6847f17ac11fc4051569086e5d7821b808a2ec20f1ce1f03c738740f1c09503c720ec568414b998a052e0a58cc282af17ac0abc5a50c3902a647d83ee814702a4051c0a305b905560aa815683c30bd426341dd826a0b820ecc12b03b3044c0ecc12d03b32ac40ecc56d03230c741944039958a00e60398038831f02740c7c099031f194430e40959c3e02564238e1c807313a456240318c8200c63218031956a00c61c18031812a00c601c8031959600c6018818f953e063e0c78191959a064622081918a2206420c7c119031d064604b8191813e1a22018c64300631904018cab500630e0c018c0950063162c018cab100632b2c018c4b30063063c018c4d700630464018c26700630644018cac300631694018c09f00631b44018cacd0063157c018c0390063148c018c51500630274018c3d900630774018c36300630d54018c03103b308fc0ecc07703b301d40eccac503b31ffc0ecc54503b30f940ecc42d03b309dc0ecc1e303b3076428441dd87a2077607182d483230d840c8c28b032310cc0c8c0e3090d063e01c818f9552063e320818f8072063e321818f956a063e1c1818f9596063e04a818f8966063e0c8818f83f2063e291818f8a2a063e2c5818f9562063e55b818f8b46063e391818f83ba063e32e818f8cea063e0f0818f959a063e264818f863a063e561818f92ce063a0f0c64103c300e40f0c64303c32ad40f0c38303c32b2c0f0c09503c312cc0f0c1f903c3148c0f0c51103c30e940f0c49f01d1077655b81dd8e46077635e81dd885a07764b381dd958607761b0850283b313242da41918c8606463208191956a06461c18191956e064601c81918e460646565819189ea06464b38191836e2b0a0c7c693139905d60f0817583ba1e2a092c1e1024b07643b940df83c60f92064c53f0435012e558804b8b0e012e5a6858c8073025401cc64100732ad401cc3830073190c01cc3d90073064401ccacb007312cc01cc1b700732b0c01cc039009710ac025c1250097135c025c0eb009716ac025c1f7009707fc025c523009708fc025c36300970e94025cabb00970274025c09900970c94025c317009701dc025c51100971ce4025cab100972b14025cacd00971694025c54500971ffc025c55f009709dc025c6b300971d7c025c3e500970a3c025c1e300970b8c025c7af009725cc025c3a900971a0c025c795097500e63218039956a00e61c18039832200e655b80398072012e334804b8b162ac201cc6410073190c01ccab500730e0c01ccacb007306dc01ccac300732adc01cc5ad0073025401cc4b30073064401cc3d9007304bc01cc45f0073162c01cc1f90073148c01cc32300730c4401cc33f0073027c01cc18f00730d8c01cc3d10073198c01cc0e300730b7401cc0eb0073032401cc0df00730e5401cc40f0073107401cc1a7007306bc01cc41f0073019401cc34700730b8401cc531007301f401cc067007305d401cc05100732b3c01cc04b0071063e04a818f956a063e19f818f813a063e320818f8c86063e1c1818f9596063e0db818f9586063e2c5818f9562063e259818f8322063e097818f83f2063e291818f862e063e562818f8ffe063e192818f8cba063e2d6818f8c7e063e31e818f8a8a063e3af818f827a063e216818f8d42063e386818f8d5e063e0c782cb81d60b2e4c782cb847e0b2e2cc82cb85b60b2e29b82cb8596104e37982f2867f025419fc191067f2b2c19fc4b3067f04bc0fb41f983f22ad2194c32506530c5c194c5451589084e100821382de084e03683fe8323084c0c8c45f0321084e32082138c86084e55a82138706084e5658213836e084e5618213812a084e25982138856084e26b821381d6084e2d582138a46084e11f8213874a084e18b821380ee084e0738213958a084e19f821384260ca655883298b4a0b363ff84c2832319040c8c09503232b2c0c8c6430323165c0c8c64103230c5c0c8cac503230c940c8c64303232ad40c8c38303232b2c0c8c1b703232b0c0c8cab7032316b40c8c4b30323162c0c8cab103231ffc0c8c191059b1f6c166c7e5059b1f3c166c719059b0b34194c54506531864194c16b06531604194c23f0653) (ReplayFast.packedGroup 6 0x53e561814f885a1482029c3630de9001e12d80078566001e23280078b0e001e55880079566001e12d800784fe001e0f080079596001e1538007904e001e56180078b4a001e00380538b9e014e08c80538856014e0408053834e014e25080538952014e03b805380ea014e035805380ca014e34b8053811a014e1928053958a014e4c780538ffe014e2a280538ebe014e147805385c6014e17a80538392014e55c805384e6014e381805382de014e0098053829e014e25d805382b2014e0ae805380a60132139c42b04e71aac139cabb04e71e5c13c41c98232072612d81c984f607260a081c9957607260b781c98f2e072635981c989861fca003cab3000f1194003c587000f2ac4003cacb000f209c003cac3000f096c003c2a7000f09fc003cab7000f0724003cab9000f001c139c42d04e709cc143c4a1050f12a4143c317050f2b14143c98f050f0fa4143c70d050f10c4143c7dd050f2aec13cc2f504f32ae413cc73504f3156413cc4d104f3142413cc4b504f3159c13cc4470e09001e0e480079566001e23280078b0e001e55880079596001e41380079586001e2d2800784b6001e0f0800784f2001e0038287850e0af634b82bd93460af63a082bd834e0af60d582bd958a0af618c82bd82260aae08b82ab8ca2129213ccab904f32adc13ccab304f3119413cc58704f32ac413cc25b04f30a9c13cc27f04f30f0413cc7dd04f31f9c13cc18f04f32ae413ccab704f32b0c13cc5a504f32aec13cc27905570afc155c3e905571b04155c12f05571974155c1a70557203c155c2e3055701d4155c55905570ac4155cac505571ffc3b54279957609e655b82798ace09e63ef82798d8209e61f48279858a09e63e282798f1609e653682798e9209e639c81fc83932adc0e4c46503932b2c0e4c82703932b0c0e4cab30393096c0e4c2a7039307840e4c27f0393108c0e4c70903932aec0e4c7970393159c0e4c1c904f310b413cc27304f312a413cc50904f31fcc13cc20704f316d413cc18f04f320ac13cc2bd04f30aac13cc7e70cc9072656581c988ca072638481c984b6072615381c9957607263cb81c98ace072655981c98b0e072655881c9904e072656181c98b4a07260f081c984f2072655d81c98f2e072638481c9956e072613f81c99566072612d81c986fe07260c781c98fce072635f81c983921af21bfc70906ff2adc1bfc27f06ff096c1bfc7df06ff1b041bfc4dd06ff0b141bfc7c506ff1e2c1bfc7f114d909e613c837f8d2e0dfe4d1837f94da0dfe0d3837f958a0dfe0ec837e839320ac0e4c4dd0393072441043ef80262b3a0f0c27f03c311940f0cab303c3096c0f0c36303c32b2c0f0c2a703c3209c0f0cac303c32d3c0f0c8b103c323040f0c8bb03c31bd40f0cac503c3268c0f0c98f03c307841f7c27d07df2aec1f7c79707df0fbc380c42b0e03209425443ef95720fbe55b83ef87d20fbe19f83ef945a0fbe2b383ef8a0e0fbe3c683ef89a20fbe216882c83c311940f0cacb03c30d8c0f0cab303c3209c0f0cac303c323040f0c6f503c32b140f0c98f03c3268c0f0cb4f03c3096c0f0c2a703c32b340f0c70103c30fbc0f0c42b03c312a40f0c51303c31e340f0c4d103c312d40f0c1e1105f134c55d43ef95720fbe56683ef969e0fbe23283ef84fe0fbe55b83ef905e0fbe1f483ef885a0fbe25483ef8a260fbe3c683ef89a20fbe25a83ef87de20c60f0883184a214a237ac3810de920be13f882f88ca20be12d882e87832adc1e0c407078313d41e0c3e90783069c1e0c98f078120be55b882f959a20be55d882f944a20be3cb882f8ace20be283882f89a220be2da882f857a20be155882d8ab220b6360882d8e7220aa380cabb0e0309fc380c25b0e031c24380c7970e03159c380c5070e031e34380c2070e0316d4380c42d0e0310ac380c2bd0e032adc380c82b0e031b04380c4dd0e0309e4380c9a30e0329b4380c701158920ae097882b8cf607fa413c429104f0c7425048258aa6144a411c4a510472c9c2544821858a1e2a40fc20b00952076463881d918220763c6881988522b0a40bcac3102f21bc2a2481384da04f2407c739101f1c9c10048079576201e204878a8fef046434947f589761dca3f6c10f09fd1a0e4d2868393221a0e3f686828fbf04bc3efc67b03ed17764c585dd8d26177609785dc8883122c220c12f088117762ee87df8d8a1f7e3ef8ab88fe70acc3f9c27f0fe72b2c3f9c4230fe71c243f9cacd0fe7159c3f9c5090fe7081c3f9c5b50fe7080c3f9c12d03c11fc60e487f18e9207f23f7c38915891fb613f87ed932213723efc27f0fbf262c26e47cd822608023e2c98f0f8b2b143e2c3890f8909fe142827e8f930fa43e4c7350ee51f1e2d487408f8b01d427046d1884a1b423e1c12d0f87044c2234665956e199633286c28f832b343e0c4cf0f8307140da47bf822e1efe25287bf883a19423ddc1130ca11ee625087b989461ee622d87b988a207723dbc80b0ec51ebe393839a891b044c246473b8996144a157c2af15791cb618a872d88c21282394c4d10a25130621484c089bb1c2426e41e183c20caa379cdf70de72c8c6fa46ef9bce1bbe1638de88ddb33dc376c3b119e9137615584dd8e76137626e86ed856a0b8a370ce1f0dc32cac70e43fd92ae0ff236ecac50dbb172422446d59bce)))) (q (q (q (ReplayFast.packedGroup 6 0x20ae1e6882b8aaa0aca26dc38101590cde1f4833684bb097426dc1d909b72aac26dcab309b70c9426dc5ad09b7136c415c61d1057195c415cab5105703c441544db83b2136e55484db9596136e3f484db864a136e55984db8962136e1f184db8966136a415c38307951f761f486c08f7f14a43aac26d0ae112fe2a784bf8f7e06aa1c2c077057b0e0427041d984b2076211bc5cb046f12cc5334233959a08ce511826c83b320cc0ecc71903b31c8c0ecc7dd03b31c840ecc71503b320c40ecc82b03b32acc0ecc32503b32ad40ecc10103b32b2c0ecc2b303b31f7c0eccac503b321bc0ecc1d904670d9c119c3cb04670f34119c7f3046717cc119c5cb0467141c119c0dd04671554119c5b704672b34119c0030467288c29441d9958a076643781d9956a076619281d9956607662d681d98ae2076630e81d9831e07660ec82338fe608ce06a823389c208ce1ca8233879608ce1e7823381ca08ce1d28233808e1d520ecc1bf03b32b140ecc86903b30acc0eccab503b3172c0ecc23703b31d640ecc35f03b307dc0eccab103b30764119c2bd04670e14119ca450467090c16f41d9825a076608981d988be07661c181d9846607660ec8540857b29ac15ec4bf057920ce41888338ff220ce3cb8aba8eab07f43aac2010eab13ec3aac19d0941136e04e84db825e136e3aa81f688331e9c20cc7ab09b5028e30280a38832028a418c82b10632ad4418c25b106309fc15944db959a136e26d8ab8905f1e9c417c7ab105f2ae4416c4cf159920ae0788ab488b31164415c41d09411f1e04e87c7825e1f1e3aa820084ab128c12ac4a104ab116422341cd9162073645d81cd839a09563e382558a52095612a8a6a904b137c412c1ab104b017c3df45d187f612821c2cab5070b23ac1c2c3850ba112fe56284bf8bfa12fe2fc84bf84da12fe56884bf91d612fe2e284bf907e16e20bdc06702f50dee25f837a88bb117439547fb850a1fee13e87108d072204341c87f0795194638c865188562ada2d7ca2508150eae0d883ab8ff6069a1b5c38d07a1055e0ab8ab286bf04ac13c43218ca20c8634183aa802b0054190421b802a0daa00dc21b00350d4610d8350818303041af44eb843613aa21ac68308690d662d783588607194418146a98d061aa2410c5af197520262d78cbc803f007c66b449b8702126e32587f28267126c09947fb82ca1fee03d82e089bb09fc26ec3e909bb137455c47f3870a1fce1c18a668fe3161456647df88c21f7e03a87df83561f7e26f87df82261efa3e3c1cd0f8f093c16f47bf8f7e12821b3c3670f691f1613681508b9712e456541dd82ee0772119c45f046712cc119c42d0467259c119c78d04671424119c4a904671284119c13504670b84119c17704670ef42a0400f801e2b3a019cab70067141c019c50900672ca4019cac3006716a4019c56f00671af4019c12f006719bc019c67500670964019c1f7006707fc019c03304670d5c119c78b04672ad4119c09d04670964119cb2904672b0c119c65704671fe4119cb0b04672aec119c15904672acc119c13d04671074119c647046703cc119c3b10467090c119c5cb04670e94119ca6f046729ac119c00504651eee25c87bb89661eee54b87bb944a1eee3cb87bb82b229ba39ccac30e731ffc3e3405381e2014e46080528d9f21c4367c87509411b2618b86b28c531b3c314c6c915a1163641f858d906e2b421ffcab107ff23e41ffc8fb07ff12241ffc58d07ff160c1ffc62907ff20241ffc1cf015105ee0bd83fe8e032aec380c7890e032d743c346ed868e2ac21d1cab30747168c1d146e195861b8601386e180461b8602286d590021d02361c7fb0e151ace21584a0880b28b45354039880a00e21abc7391575005600f801586ae005666e801599b6005600a86b399861ace5888cc48183086c060cc6b01811a5e71786978dc238c2341ce730d070d8c73a46519da219461fd8ece803f007c2d7ccb10b5f04bc659421b9566086e5d8821b975e086e10d85af8b5e2ada00accd500290ae615c86518daa2b0a30fc719054d177603b84e08aeb16b430e4521956e14862d18520829f05640a7c9a7029f2b140a7c25b029f2acc0a7cacb029f0fec0a7c2a7029f0acc0a7c14f0aeb10ac2bac3170941148633486bc89ff191c3124159956605660ac810081bf027406fc0df098511960b7846595da05c21e0c6ed15750dfe3d587f88203001c080c25b02031194080c5a102032db4080cac502030c5c080c07502031284080c11702031294080c2f90203069c080c1ab020304043dd434b96521422198c87f06950c6633483198aea187a160cde705830b046f442c595860b162d782c58b460b1613482c5856e2ac215ec70915710076270801d803a0352143c7a70ff106d60da8acc84f71fec3a04279813207da139c035043d078655881e1856e00820e4c11309fd070e19886c282bb16240aec1c30b05001e5598007800e05664cf815984b6056615381598566056612d8159933a05664ca81598fee05662c38159956e056655881598b46056639181598bba05663cb8aba800f001c0accab302b3096c0acc9ab02b3269c0accac502b32b2c0acc2a702b30acc0acc14f02b310ac0acc3170941053e4d3814f958a053e4d5814f96b6053e55b814f8e32053e341814f862e053e413814f8942) (ReplayFast.packedGroup 6 0x1eec55d422f8be608be5128aba833f0f8c0cfc4b1033f066c0cfc5a1033f0cbc55d419b956a066e2d6819b815a066e1ca81d883132ad40c4c325031306240cdc9a703372b140cdc381033701d405641898202062655a8189864a06260c4819b87c6066e0cd819f815a067e1c1819f8b42067e32f8aba833706942504189956a062633481899562062604c81898632062622081898b9606262988aba8203040455a40c7956a031e12d80c780a6031e55a80c787ea031e06381018b2e0cc2063cab3018f014c063c641018f2ad4063c7e1018f1fac063c3f5018f0c94063c101018f0624063c14f018f031c0cdc75903371fcc1ca418982020626559818980a606263208189956a062631f81898fae06263f081898fd606261fa81898fce062619281898b5a06260a78189818e0626333818987c606264158189827a06260c4819b83b202b20c4c5a103130e040c4c7f303132b140c4c5cb03131d240c4c9dd031321a40c4c509031313440c4c4cf031315640c4cab903130bcc1cd40c787ba031e55a80c78312031e2db80c78fe6031e063819b812e066e2e5819b83fa066e023819b833e03620c4cab503130f2c0c4c3cf031302b40c4c35b031316140c4c55d031303540c4c0470313067c1004101864a0406559810180a60406320810187ea04061ee8101956a04063eb81018fc204063f581018fce04062118101957204060c481018dd20406080819b833608be063822f879608be1e7822f86b608be2c2822f8aba08be10081bb808e0352063c5b7018f1fcc063c097018d066e192819b87ba066e55a819b9566066e2d6819b83b2066e0cd81bb815a06ee04b85b683372acc0cdc5ad03372ad40cdc1d903370c940cdc3dd033713840cdc38103372b140cdcb69033708bc0cdc0d9033706ec0cdc19b027908be427822f935208be25f822f8cf6160a0ecc06f03b32ac40ecc66f02d506ee3f981bb93be06ee0ca826c833719ac0cdc22f07b506261fa81898c7a062631f81898fae06263f081898fd606263f381898c1e062604e81898846062655c8189956a062619281898b5a06263ef81898dd20626080818985660626562818995760626434818996d2062640781898eea06261d48189837606263188189888606263c781898b7a06260c4819b8db6066e0cd81d989ba07662e181d99562076633a8588837702740ddcab5037703540ddc0d903771fcc0ddc23f018f172c0fb40539566014e2d6805383b2014e3f180538fb2014e3f480539552014e5558053952e014e5658053959a014e12e805384b2014e0dd8053956a014e02980c78c3a031e0c780c680a70c94029c0f100a70f74029cab300a7195c029c66b00a70f2c029c0530b6d031e0638755864a1d56078875587ba1d56211875595721d5655987558b5a1d5606a875581b21d562db875580de1d56029875595621d5633585c78bda1d52029cabb00a728b4029c0c700a703c4029c32500a72acc029c7df00a7025c029cac500a723ac029c6e900a7171c029c0530f7f08fc06c46e9825e1efa2e3c2010b8f07dc2e3c1d10b8f172c2e3c0ff0b8f0fec53440c79576031e19280c781e2031e1ee80c78846031e55c80c79566031e2d680c78b8e031e37480c78c3a031e32b80c79052031e33580c78796031e27a80c787ae031e063880e8dd32aec374c3dd0dd32acc374c5ad0dd30274374c6e90f8f0f5c3e3c3570f8f203c3e3c7c70f7f044c3dfc12d0f7f0f8c3dfc44709451ba604e86e995661ba633586e98ae21ba630086e989121ba655886e98b161ba609586e98b6e1ba602382008cd7195c335c5290cd70f2c335c0030b6d171e07885c78846171e55c85c79566171e2d685c780a6171e0ca85c78be2171e2f387be87bb0d541eec39307990f6e29481959576065639383d680a703c4029c42300a72ae4029c32500a72acc029c5ad00a71464029c61d00a717d4029c5f900a7195c029c82900a7014c0cac529032b0f340cacac5032b0e7c0cac873032b21a40cac19507b710ac1edc2b307b7156c2514195958a065647581958d7a065635f81958ce2065633d8195875206561f4819587f6065641f8195945206562dc8195832a1dc20ddc259037709740ddc1d903772aa40ddca9703772aac0ddc7e903771f640ddc7e303750bce34582f3958a0bce2fe82f38bf20bce1d482f38b8e0bce29b85b883772b2c0ddcacd03770c940ddcab3037716b40ddc1bb05e70f8c179c83105e7128c179c4a105e7056c179c47905e72c54179c1a105e7116c179c2e105e72ad4179c0f105e70acc179c42305e720ac179c55305e7156c179cab905e72aec179c57105e71874179c18f05e71424179c3cf05e7172c179c5a105e716dc179ca6905e70744179ca2d05e70804179c5f104d90a4e3008ab883772b2c0ddcacd03772acc0ddcab5037719a40ddcab103771ba40ddc6fd037719ac0ddc6fb0377199c0ddc12f03770c940ddc0f103770d7c0ddc0990377108c0ddc4b7037708040ddcab903770f6c0ddc35703772b140ddc78b03771e3c0ddc873037721a40ddca3f037716f40ddc5b903770f740ddc3e9037706ec149c77505271564149c5fd052717e4149c29305e70bcc56843db87b620ce1c0883380e220ce2ae8833808e036a418cacb10630d54418c4cd0a2520ae1f1882b864a20ae32b882b8a0a)) (q (ReplayFast.packedGroup 6 0x1744051c53b01470414051c15b0147299c051c8ef0147029c051c7d901472adc051c53f01472acc051c05d014705bc051c045014715c4051c1bf0147028c0f3c1e7043914f62e5853d8e3e14f655e853d854e14f6154853d8a7a145234acacb0d2b1eec34ac3c50d2b13ec34ac7d70d2b1a5455a47d78ba21f5a34ac3c70d2b1f1c34ac4630d2b1f7c34ac3610d2b2b0c34ac4fb0d2b1c8c34acab70d2b046434ac1490d2b05bc34ac6950fc709943f0c4e30fc304140d3469590fe1a5657886958d261a523efcabd0fbf0a9c3efc25f15690efe55d83bf877e2aca29ac5cb0a6b14d43efc60314dd1f1e55987c78f8e2aea3ecc4f315951f5e25087d78b961f5e29d87d788c21f5e2098a668f8f0efc55c47bf957a1efe32084b9957a12e63d38710877f0efc25ccac309730d8456543bf8f760efe1e283bf95960efe27d83bf89720efe1df87bf8f8e1efe48787bf90fe1f5a1dfc3c7077f1eec1dfcacb077f1efc1dfc7a7077f24341dfc711077f09641dfc3bf05651f5e25087d789621f5e1fd85ba8f8f1eec3e3c3630f8f0f1c3e3c7bf0f8f19043e3c7a70f8f245c3e3c7110f8f23a43e3c8ef0f8f09b43e3cab50f8f188c3e3c25f0f8f02742ed47bf957a1efe12c82a68f770f1c3ddcaab0f772af43ddc259054d118e1e3846388c61eee55587bb957a1eee12c82a6846b2acc11acac3046b16b411ac60b046b1c3411ac61d046b09b411ac2350e81118e56584639566118e23187bb957a1eee320838a88c7118c1dfc259077f12cc1dfcab3077f0d841dfcac3077f12e41dfc363077f0f1c1dfc3bf0f772ad43ddc58b0f7705643ddcab10f770f7c3ddca670f7716943ddc7090f7724443ddc8e90f7723bc3ddc5db0f772ae43ddc26d0f7702743124463878e118e3dd846384b20aca0acc46302b11eee55987bb957a1eee320838a850b2b34142c28507411da655e87698f661c4236ecac50dbb23c436e475586c22b0a39dcd430e770d5c6a240c981922ae21f8c24907e30fc43ba469b8d361bf63288aca8d670e0435946a981321aa2297c2cd15890fe670483f98de614ba1eecab907bb12ec335438d87ba0e362db838d87960e361e7838d871a0e9200bc01707f117560e785d48ddf17cc377c3ad0ddf180c1d046e98ed61ba65b4875c80832ad4020c3810083099436d4021956200861a1802180420106011804180821ba60148ace84e7011c13946db956a1b6e03a87688da7162c55846b3956a1ace03a876884bb16b412e46a995621aa62d282cc8b1f2b142c7c5c90b710dd655a83758702163a166c099059b2ac4166c5c90599072e22786c8838307040e540bf816a02fa1b9c37506e70c0c1b9ce5306e7189c1b9c3730d531a5c710458b956a162e132858a8ca72ae4329c7a70ca51a2e55c868b8cba1a2e3c087c48d0728ac171442f8e3210be251842f885e2ada335cab90cd71e9c335c26d0ee9197647584048ca70fa4329c26d0ed907ee0ff81fb960607ea2c7c58f15690d9e565836786ce1e32318c461094108be1178aca851f165c3414275851e09d613a82e284931dcc124c2490ee916f654b8530817b1e3405ec0bd0a11136e2d0858a88c726740a7443f8972142205dcacd0177133c05dc1c70177071405dc46301770b7405dc0bb087d0d761ae8820898f103c39d41eb8e1a07ae0f58664858b0b14263c42d098f2674263c9a7098f26ac263cac5098f0c5c25044c3956a130e12d84c381e2136a162c2c51565122e20e848b896a1422231c1c508c72b34231c4cf08c71f04231c0e3087d10d667b84358da633d2181ce55060710d4181c6a906050b1637e82c4875312dc16e42c5934e0b161d482c595960b1656282c588c60b1624582c58d460b162d682c587c60b1656182c586c20b12245c48b09871be435e448b933a122e4d3848b9356122e565848b8d922b12231c99d08c7269c231c9ab08c70ea4231cacb08c72b14231c6c908c71b04231c5ad08c7130456144418ab60f321d4c99d075326ac1d4cab707530ea4220c6b315950f6e55c83db88e20f6a203c0f1029d09e6090827887b7111c1edc53f07b7071411043a9934e0ea618b8ac485731bbc15cc2b915610c0e7518302861b13440a842f3959a0bce512851084bb2adc12ec04504bb169412ec6530e0506fe30e81bf837e15c2121ca95048709fc121c7090487090c12ecabb04bb1e6c12ec65f04bb191c21b422f88561e320fcc68b03f31a340fcc53707d1067e4d183e883133b840c4c4630619031e4af80c793ba1d8a019c0331595014e2fb80a280672acc019c05300672ad4019c64100671f5c019c7e100671fac019c3f500671f9c019c3250067031c019cacd0067096c019c10100670624019c1590067067c019c03303f3066c0fcc48b03f316840fcc32f157500ce5668033956a00ce01981f98be607e65128aba80670acc019c12f00672b34019c3cb0067162c019cab100671974019c675006707e4019c42d006710ac019c4fb006713dc019c40700671374019ca21006507e61e781f9879607e656681f9956a07e625181f9898e07e655d81f98f7607e651281f983f208be2bb822f87220e920cfc325033f2ad40cfc101033f05640cfc5ad033f0f8c0cfc4a1033f11840cfcac5033f2da40cfc19f045f08bc12ec0ad04bb01dc12ec19d04bb130c12ec1f704bb) (ReplayFast.packedGroup 6 0x7ac08fc2a7023f07ac08fc11f070b2b141c2c337070b0e141cdc64115650e163598ab4866f099455a4271957609c613883379456201a174c64115650b5e56582d7956e0b5e21582d78a120b5e108816e823f047c16bc265156909d65158275944a09d6416839a84670f8c55941bd85ba06f655d81bd816a06f651281bd8f56110a0cdcacb03371c640cdc651033714240cdc20d02dd064e565819386aa1b1a08fc5cb023f1d5c08fc759023f277c08fc11f032706f40c9c19b032707ac0c9c2a7032704ac0c9cab50327064c119c23304eb2adc13ac71904eb01bc13ac1a704eb116c13acacb04eb080c13ac78d04eb103c1d54233825608ce5658233840608ce3c682338ca208ce20b8233884a08ce03783aa83272b2c0c9c355032506f60cd81bd959606f60de82338f1a08ce1f18ab2837b07ac0dec35503272ad40c9c12b0327162c0c9c06f0327080c0c9c5b70327011c06c411f83d6047e153811f9562047e2e5811f8eae047e3ac811f93be047e0cd811f83d6047e08f819385ae064e0c981bd958606f63ff81bd837a08ce2c18233870a2ad208fc5cb023f1d5c08fc759023f07ac08fcacb023f047c119c7cf04671f94119c23304eb2b0c13ac36104eb10a43c64233956208ce2e582338ea208ce3a482338eae08ce3ac823393be08ce0cd823383d608ce56582338ffe08ce0de82338b0608ce55a823380ee08ce06c823389c208ce1c1823386ee08ce1058233885a08ce119827585d209d2119c5cb04671d44119c7490467277c119c75704671d64119c9dd046707ac119c19b04672ac4119c1bd04672ad4119c7ff0467160c119c07704670364119c4e104670e0c119c20b046710b4119c685046708cc19bc9a9066f290c19bc1a7066f06ac19bc12d0db108ce283823389a208ce56582338afa08ce19b8233956608ce26c8233899a08ce55c82338466054219bc57d066f0e0c19bcacb066f16dc19bcabb066f011c19bc32f066f28ac19bc203066f2b3419bc119066d09d61b18275874a09d609e82758ed609d60018275848e09d61eb82de84172b2c105c50904171e34105c4d10417174c105cab304172aec105c44304171e3c105ca4304172894105c82d0d15064e55a81938eb2064e55881938b96064e3ab819383d6064e3a881938e92064e4ef81938336064e16b81939586064e3ff81939596064e0de81938b06064e025819382d6064e06c81938326082e4c7820b9486082e427820b9566082e1f1820b8f1a082e1b1820b8ba6082e2a2820b8ebe082e3c3820b841609d20c9c1eb03272ac40c9c2d703272b0c0c9cacb032706f40c9c16b032713840c9c377032703640c9c04b0327064c332c7a90ccb1e34332c3a50ccb2acc332c0470ccb080c332c1190ccb13d4332cab70ccb19943ecc2050e191ea621687a988561af216bcacb05af0d8416bc78d05af10b416bc43305af2adc16bc7c70d79064e0f581939562064e3ff8193837a064e0b581938b06064e0c982d789c20b5e34282d785ae1ea616d87a987061ea653587a98faa1e2a0dec5a51565064e55881938ffe064e0f581939596064e025819382d6064e2c1819381b2064e0de819383261ea634287a98af21ea643487a995661ea631e87a987c61ea63c687a986c61ea62e987a9827a1ea655d87a9830e1ea651587a995a21ea63d48442823f2ac408fc5c9023f2b2c08fc2a7023f194408fc78d023f0d8408fc11f1565066e0f5819b9596066e0cd87d98fb21f7e04c8ab48fb30d843eccac30fb32acc3ecc3550fb30d8c3eccab10fb316943ecc7ff0fb3012c3ecc13d0fb3160c3eccab50fb3073c3ecc0770fb3025c3ecc5b70fb30e943ecc0050fb30b7c3ecc2470fb31d7c3ecc86f0fb30c94056419b83e2066e0f5819b9596066e3c6819b8a0e066e55a819b812e066e04c819b9562066e559819b87c6066e153819b8856066e214819b8ca2066e320819b956e066e561819b8b46066e0ec819b834e066e24c819b83361f661e687d981ba16da128c4c904a1169e55b85a78b4a169e2d387d995861ebe2198166861f0c3c3d7c7af15751f5e0b584e083d707ac55943f587ea0a9a3bcc1d9034d1a8e09e86a38d461dd2345c7790d150b5604b82d4890f025c243401f803e33ba321c01f19d90306060880887eb2acc0f5c64303d70fd455e414380c6050a093c1eb156d01660938ab6809f013c02c40eb81d62b2a366c7230d99122e2458aca818f19c4063442f8e3e10ba06fc09901bd1f1e2d18ab2835326740d442a98ce20aa2232c465156d145e28b85408f77136416e47af944a110a1fcce0d07f3383c1fcc3f91c151bf61d985688d37177c25446958f560a12124cab904931e9c12442398e9608e611c87408af71ebc55c453d8b96141a19bcab7066f1ec419bc507066f0cdc360446395720f1e2b183c7963615a2124c72704910efe21983bf86c21e320f3c1e715790aa64d182a98ffa031a0f3c723071506fe15c81bf8af62b12082c1571585028e051810589f62b2a051c3c70147118c051c7bb01471f1c051c69501470414051c0a3037f2af40dfc5cb037f0f140dfc4a1037f17440dfc53b037f14541544105933a14f2051c46301471a54051c3bf01471f1c051c5cb01471eec051c36301470f14051c71f01471c64051cab301471904051c6fd01471a6c051c4a30147))) (q (q (ReplayFast.packedGroup 6 0x4a40a645e3957a178e3c987be8a3f180c28fc99b0a3f29ac28fc74d14e10d2e1a5850687372b341cdc37d073718bc2db41659562059601b851e81270fa433540838126020e13180838ec2020e55480839596020e11f80838126020e1c180838ec2020e2f580839562020e04e8083852a020e270808381a2020e077808381da020e3a78083871e020e29c808383ce020e38f808389fa020e55b808388a6020e08d80838362020e01580838736020e0418aba8127024c0b2c0f10565024e3b080938f42024e4cd80939552024e2f580939562024e04e80938c42024e2d080938c4e024e0f5809381de024e0768093871e024e29c80938e3e024e037809381a2024e565809380de024e55480938f42024e0f38093956e024e08d80938362024e0158093834e024e0b280938cc2024e55d8083956e020e25c8083905e020e55c8083876e020e1d0808390c6020e04980838106178a330caa90cc3149455d46278c42189e2d083948c431e84310caa90c4317ac310cab10c4317c4310c5e70c430274310ca6b0c43299c310c5cb0c431d14310c06f0c432b2c310c6270c4307ac310c60f0c431384310c0d90c430ddc310c37d0c431604310cacd0c432aec310c6210cc31344330c4cf0fe918be2ae88568c4f2b2c313c7a10c4f2aa4313c7110c4f189c317cabb0c5f2894317c82f0c5f0e84317c3b50a0d189e565862789c2189e06c862786ee189e1be86278b02189e55d8627905e188637785068b03288c2c0c58103790d9655d83658f260d922a8c8c10aa3231c2a8c62115850cde061833781ca0cde2a88026864319f4190c66105c50c0e42383039c0a0c0e70083039c2e0c0e71383038c5e0c0e000830386060c8619083379ca60cde19b86268cab10ac25446438caa2ada18dc31b03f918a66fd86299c1a0ae642382b8886b01d40d543db84ca0f6e08c867286e72b341b9c3db076d0bc61b082f186c61d72160c2bb0cc502a655c80a9959a02a62d780a98f7a02a632280a8857338941b9400794ae001a10dc2f11571052e204814b903618a200ac01f002b086c00acabb002b00540a5c4351a19007e060801f803e052e668814b8572052e55c814b8c86052e0a58cda8573030415cc01f0573334415cc643057316fc66e41bf837e0ae656182b985720b061608ac48437341c10d420f840a083e107855890c7059c431c40d0da1218632b85068a4b2af4292c7970a49217e35b885f808a059a42ecaa910bb1c8c1c7485b81e2216e55e885b8f46216e38c838e90b3069c42cc1ab10b3017c15540c18182204e647881383d632322cdcab30b370b7c2cdc26d0b3722b42b842c18b360b061608ab08aa300dc16e44758b4211d64788038879b138c1e6ca6d079b168401c4189831211d2125c42904970fb4125c31d0497142c125c551079909065158a6a845709041254229845208ae115881280e701cc412c461104b0c5c412426384c62166078885987060e5242ac25f10ab03c442ac38107291f763ee8ab68f332aec3ccc79910ab17ac42acab110ab17c442ac5e710ab027442ac06f10ab0e5442ac85501b11f7638687dc88df1b04237c46f07d11bce70286f39c2a1bce70b86f39c121bce3798dfe90272acc409c52910251b6e1c086da8c5b18b42944857899a0e8242ac0b510ab0f5c42ac5810b6d1c6e55b871b92ce1c6e38d88558cce0f82429c11310a704b4429c2e110a7111c429c40f09512146320885191820cd231bc09f0c6d213e3cb8aba90970bf4425c181035921262ae85688b3f11342cfc45705c1096612c859e908f393c423c3251c99211655e8845905e1e92420c27f10831c24205483f854e20fe159883f8e3220fe13f87f8907b1344289483b8b9620ee25985ba850f1e5414345af959a16be3de85ae90531344414c42d0a110afe53382bf857e29b23d6cabd0f5b1c443d6c4b90f5b1eb411045e98cde17a62f4882889c729b4271cb6d14dd04a609484e3834e138e07e84e28ea3047c3a8c7510ff1189e6fd86278c4e20ee7098e228387070c55b4839957a20e654b8526906f2aac53346df8e3e1b7e3cf87f883c31b7c0f0483589662b2a111cab90447088c41acb1b0439003e558800f804e003e00c800e9067009c419cae1004520b61fb882d88be026a415c3af0949208e22f8822885f0c74217453f956e14fe29f846490531cc43ad482185661c423d7cab70f5f010c3d744118b4210461c08411870610462088ac48baf2a5c2ebc5d7159920264048ab68d8f1b1c09f42a583d60a961528710819311ac064c455019314fc064c2e101930324410c11d02dd202609186e6900f2b0c403c187100f091c403c5fb100f2b44403c8690ebd1fd641781508fd32aac3f4c8f114d51f9e3748ac28e0f133c3834705899e1c123f1c5f10d851f7e13883dc8ce701d426f4555959615562198512868b1e8c1a2c99d14dd0c6e3398636853f0d8414fcac3053f16b455942978aaa0a5e02d8297868a0a5e14b829f86360a7a3b2c75f0ecb2d443b246b581ba1ad23ecc64705bd1ea655987a984da188a363c00909751ace29f86b3827e1dca345c65102cd1a16555838a843f014c10f466589a2199627b8665905e1996267866582de160e3fa8ab887372a7c1cdc52715750e161d58220866f382c19bc6f31c11090e136824384862ae208fc337023f) (ReplayFast.packedGroup 6 0x1ef63e887bd84321ef61f187bd825e06c23cfca970f3f0fec3cfc79f0f7b08642b247ad86fa1eb62d087ad95621eb603787ad8cc61eb61fc87ad94d21eb616f87ad8c061eb651587ad85fe1eb61cd87ad82561eb605f87ad808e1eb601a87ad834e1eb61fb87ad83621eb60b287ad88b61eb656187ad8a521eb610c87ad86721eb637387ad95721eb639387ad84da1eb63c787ad82a21eb60be87ad89a206d210cc82f04331e9c10cc3b7043305ec10c407386fa01ce2d08073957a01ce54b8073956201ce299807380e61eb621687ad88561eb620e87ad88521eb655b87ad95861eb615487ad8cb61eb61fd87ad8f3e1ba62b286e98a9e1ba60bf82f68cb72adc32dcac30cb716b432dc2a90cb70fe432dca690cb70b7c32dc5290cb728ac32dc2ff0cb71ba432dc0bf0cb7205432dc2e30cb71cbc32dc65b0f5b1e3c3d6c1e90d811e7e037879f87f61e7e51e879f8aca1e7e2a7879f897e1e7e36c879f888e1e7e1d787938e4e118a039c05700e72af4039c53300e70df4039c5a100e72ac4039c06f00e701cc3c9c6630f270fe43c9ca690f270b7c3c9ca2b0f270bfc3c9c5b70f2702fc3c9c12b0f27069c3c9c3f70f2706c43c9c1650f27146c3c9c45b0f2702043c9cac30f270b443c9c5290f270b4c3c9c29d0f270a6c3c9c6e706732b0c19cc3390f270aa43c9c3b10f271e3c3c9c72f056b1c3415ac2b505c5041e059850a803303b400ccab700332ac400cc4810033120c00cc543003100961e184a28033100400cc03b003305c400cc14300330064012c025020f0434083c1070f27142c3c9c3c30941094e475825394d2094e12985b880432adc010cab1004311c4010c4810043154c010cacf004300843c9c50b0f2700ec3c9c10d00f11a6e2a5869b89260f520d0c1a10d35098621582618ca20982377c4810ddf0c442514079956e01e60b88079804e01e609c807980f21bbe18885ee8ac30ee42b043738e9e0dce271837395760dce51283738c060dce55e83738f260dce2088373872a0dce377837383d60dce1c783738a720dce55b837389720dce32883738a660dce417837387420dce1da83738a1a0dce25a83728f2702743c9c5eb0f272ac43c9c06f0f271cec3c9c74f0f27138c3c9cabb0f2728943c9c6030f27149c3c9cabd0f271e4c3cfc3950f3f07ac3cfc0ef0f3f03b43cfc5390f3f12e43cfc5330f3f20bc3cfc3b70f3f12043cfc4830f3f11e43cfc5df0f3f069c3cfc1b10f3f116c3cfc02b0f3f111c3cfc17b0f3f0eac3cfcacf0f3f01f43cfc2190f3f0044013479380de1e4e3f9879387f61e4e09581a68ec3128c3a6c3b90ac51ab602186ad808a1ab656186ad8a5215c2293c6ad0a4f2af4293cacd0a4f2a5c293c74f0a4f04c4293cabb0a4f149c3a6ca250e9b07ac3a6c5f307291cee06c873b96120342098c9dd02631d14098c74f026317ac098cab102630fec098c9a70263290c098c565026301bc098c1a7026304c439dcabb0e771eac36c46ef813a1bbe11f86ef90b613820b4cab702d305bc0b4cadf02d11ab63a786ad957a1ab656686ad952e1ab627186ad944a2aea33ec8331561198e1fd8663934e198e25486638bbe15f603781a689fb04c40d3420b9572082e511820a88f72b2c23dc3610aa90fe651683f991d629a215ac8150dd103f656180fd8ae203f612386e881070994041c0fd0107098c041c083056b03f415acaa9056b03c4153408381fa020e04182b587f20ad656682b595760ad613e82b595720ad639382b593360ad613f82b581e20ad63a782b58be20ad62f382b58cba0ad616f82b587e20ad613682b585fe0ad623d82b5856a13f61ca84fd957613f604e84fd8b4213f61be84fd893613f612084fd93ba13f617184fd847e13f60f484fd81b213f605f878e87f3266c1fcc0fd07f303c41fcca9307f32aec1fcca2507f315f41ca420b85be082e13683f881fb1d3c07ec08301fb2af407ec0fd04170e0c105caa904172af4105c53304170a941ca40fd810603f655e80fd8a6603f63a780fd8bd603f655880fd8be203f604e80fd955203f615280fd867603f638f80fd80de03f61ca80fd81b203f627e80fd8cc603f624d80fd8b9603f63a280fd93ba03f655d80fd8f3203f63c780fd876203f607e820a8cc71c8c331c1b10cc7046c55b46618ffa1d021fcc9f302a1020e0418aca837f06fc1fc435d90260d720c1c81303050db60df836c801706fc00542ef8e760bba00ac0150cc31cec356462f8e763532313c1bf1bd9007e00f8d068c43007c684451f8e76353a234c73b1aa10d360df8dee855b06fc6f840c181823342041c083055b2aa4156c34d0559020e11f8083813a020e0418469870611a627084698c4211a60788469957a11a60f584698bd611a655884698a3e11a655b8469957611a608d84698f2611a625c8469871e11a629c8469957211a627e8469905e11a60a4846988d2189e1d586278d221eb2310c0f10c432af4310c79f0c431c7c1c7451f813a147e1c1851f89c2147e078851f957a147e0f5851f8f42079a041c0830a3f17ac28fcab10a3f027428fc51f0c43266c310c5a10c431384310c0d10c4307ac310c0f10c43039c310cabd0c431e84310c5350c430e3c310c5390c43079c310c71f0c432adc310c11b0c432aec310c4b90c4320bc310c5070c431424310c3a50c43)) (q (ReplayFast.packedGroup 6 0x2ae0d880ab876202063c780818f0e02063018284805313cc2b4402181ca00860738284801b2aec006cabd001b0dcc006ca97001b2aac006c527001b179c006c5f1001b020c006c74f001b17ac006cab1001b0274006c00d0043269c010c26100430fe4010c2df00430bfc010c021005307ac014c0ef005303b4014c6ef005308fc014c73b00530204014cab700530484014c03b005302c4014cacf005300a4055c0ab0167009c059c4cf0f3d02c655b80b183d602c616f80b1816202ce55c80b3849202ce13680b3828a02ce35681708163120c058c4cf01630a441cd40af899e144a01dcab7007700ec0b3408183d6020655e808184c2020655880818e3202063d28081908a020629980818f4e02061cd80818bbe02061cd80818906020655c80818dde0206076808181de020617f8081956202060558081959e020604080af828202be01d8172815702e4055c0b1015700a4055c2dd01570e94055c107004502063338081961202060f5808185fe02064d3808187f202061a18081810202ae1d080ab8c0602ae10c80ab94d202ae56180ab8a5202ae2d680ab855202ae1f080ab900202ae2b880ab92a202ae12380ab881202ae3b280ab909a1bfa040c3b50103142c040c0b301031574040c3370103004c0a6404f815e013a03ccac300f30aa415a403587da00d61b08035863a1102010c5f10043179c010c74f00432aec010c00d0043269c010c3f900430b7c010c2ff0043020c010cabd00430984010c37300432a5c010c527004317ac010cab100430274010c06f00430684010c39500431cec010c5a100430e04010c37d004316dc010ca69004302fc010c0ab0043011c010c037004302c4010c1650043146c010c603004328ac010c02700432b0c010c801004316c4010c5290043008401ac03500f3114403cc45b00f3066403cc08100f3042c03cc07901fb2adc07ec6e701fb04fc12440798cce01e638c8079855201e2040c1b50103132c170407985ea01e608580798e1a01e60b181c2806b2b0c01ac5a1006b128401ac4a9006b1b3c01ac323006b0c4401ac3af006b120c01ac75f006b08e401ac70f006b0e8401acacf006b091c01ac245006b1bec01ac6f7006b133c01ac82f006b00ec01ac12702a100865588021957a00861308021834200860b280219586008601b8021804e00862d880218a3600864008021808e00862998021804200d6228803588b600d60cc803585a200d61698035853a00d601a8079956e01e63738079849201e609f8168806b2b0c01acabd006b199c01ac719006b0aa401ac03500f3128c03cc32500f30ebc03cc75f00f30f1c03cc2450ca500d655e80358a6600d62418035888e00d614d803585ea00d608580358e1a00d609d81c28043146c010c16500431284010c1b3004312a4010c32300430ef4010c0810043154c010c021006b142c01ac10d0671003655d800d957a00361b9800d9556003654b800d8a4e00362f3800d8be20036041800d8e9e00362f5800d9562003604e800d80de003639d800d806a00361ca800d83d600360068079843201e6561807980f203f621680fd885603f655b80fd8b5a03f607e86e880f307ac03ccab100f3198c03cc3f900f30b7c03cc079031714a40c5c18b090315c4240c5b1090316b4240cab70903046c0b3418b80de062e300818b8c0a062e55c818b899e062e1cd818b8bbe062e39e818a87371584251418b80de062e23c818b8bbe062e348818b8756062a172c54f091d08661f6821986c2086634d882680f3153403cc54700f3128c03cc3c30a2500f61838626801b07ac006cabd001b2a5c006cab1001b01e4006c00d007b10b401ec42b007b107401ec429007b2adc01ecac3007b16b401ec03d01fb0fec3c9403d80de00f62a7803d897e00f6223874c801b03b4006c0ef001b07ac006cab1001b01bc006cabd001b198c006c761001b04ac006c3f9001b1204006c483001b11e4006c485001b069c006c1b1001b0b7c006c45b001b00ac006c447001b0eac006cacf001b0bd4006c00d007b05f401ec2e5007b009c01ec67d007b00ec01ec011007b00f407ecac301fb2adc07ec21901fb14a407ec7a501fb03f41cdc57107371c541cdc72107371c341cdc5fb073728ac3b7407983d601e601a8079957a01e654b8079955601e655880798a6601e63d2807980f20e6e216839b88560e6e20e839b88520e6e55b839b95860e6e2d6839b85520e6e1cd879387f21e4e16f87938a5203f21cdc3fb073728f41cdc5650737153c1cdc47307371b641cdc4470f2501e6076807981de01e60f58079956201e603780798cc601e61fc807985be01e60958079834e01e61fb8079836201e622d8079805601e61cd807980f21eb655b87ad8dce1e7e14986ac873714cc1cdc1eb07370e6c3cfc3ed0f3f128c3cfcac30f3f0ee43cfc5ad0f3f14a43cfc3c70f3f03f43cfc6a504910e6e22d839b8ab60e6e249839b888e0e6e1ea839b85ea0e6e0be839b86c60e6e1b0839b8ba60e6e14f839b8f120e6e561839b81fa01ce515870c806b2af401aca97006b2ac401ac5a1006b01cc01ac7ad006b00d41cdc603073729a41cdc3fb0dd100d62148035958600d62158035956e00d61548035883a00d6216803586fa00d62d0803580de00d654b8035873600d60238035806a1e7e3cf87bd8cb6) (ReplayFast.packedGroup 6 0x31e3d380c78e4e031e25c80c78f16031e51e80c7945a031e51580c7818e068616f81a184da06861f481a185c606864fb877683332ae40ccc4cf0441062e230818b8d922ada0a1cabb02872af40a1c7a1028717ac0a1cab1028700340a1cac5028701c40a1c09d0287050c0c5caa903171c7c0c5c33b03170e640c5c43b03171eac0c5c82f03172b340c5c381031713840c5c0d7031700840c5c18b03331c6c0cccac30333068c189418b9572062e139818b874a062e21580ae82e72a5c2224143957a050e1308143801a050e0a68ac482230b0c0c4410d95420dfa041cacd01072a54179401786c6144a006c00d002f098c00b406989a21aca007c143001d018e03784f880330db400cce13003306fc00cce290033000415c4017957a005e00b8019959a006600680198bd600665588019813a006600c806380de018e14a806390722aea00cc26b0019005e00b8019801a00660418019957a00662f580199562006604e801987060066037801984de00661ca8019852a006655e80198032018e137806380de018e22f806389f2018e55b80638706018e3d08063834e018e2b280638a9e018e08180638bbe018e15580639046018e1dc80639586018e154806380c601a656580698e2201a637480698a6601a62a0806989e215aa031c45f00c709bc031c06f00c7069c031c5df00c7040c031c56500c71e84031ca4100c72a5c031cacb00c71ba4031c07908c500661308aca802f003400bc083002f17ac00bcab1002f005c00cc26f0033117c00cc06f003313f41724017801a005e55e80178f42005e04e801782e6005e00b80198e32006611f8019852a00665658019906a006655d8019908a142200bcacb002f2aec00bcab7002f1d1c00bc173002f003400bc383002f020c00bcabd002f1e8400bc5eb002f2ac400bc09d002f1bbc00bc063002f12a400bc4a1002f11c400bc111002f006400bc069002f12cc00bcabd002f150400bc031002f12e400bcab9002f1b9c00bc01702cd01a61c18069957a01a614a806989c201a625c80698e2201a61e18069957201a641780698dce01a6257850c8033003400cc4b30033020c00cc00d003305cc00cc74700331bbc00cc063003301a400ccab7003317ac00ccab1003312a400cc111003311c400cc3830033027400cc5410033043400cc01901a901a60068069956e01a60b98069813a01a639d806989660432031cabb00c72adc031c00d00c72af4031c7a100c717ac031cab100c7115c031c44d00c70624031cab900c71e9c031c06300d312e4034c60f00d31dd4034c13f02d1018e2f580639562018e006806388ae018e22680638a76018e55b80638706018e04e8063821a018e39d806381aa018e034806380c6062e076818b827205a20c4c0590dcd043655e810d801a0436520810d821a062655c818986ca06262e985aa82e709bc0064137945a04da0b8c1890bb10596230872a82c70c241a6414d862e18c20a2cabd028b2aac2f140fd958603f670480fd8a0203f2098c6410d09049e5658127899e10fa086c42b0bad0036132800c821718ac568410798aa041e05f8c5281fb384431440b391e220da058c31708b102ae193862e80f32aec03cc7a70d7500ee160874a806b2a5c01aca2509c50036565800d801a00d607880358e9e00d62f58035956200d62f880358bce00d604e8035806a00ee216803b885600ee214803b956e00ee561803b8b5a00ee153803b856600ee13f803b80de00ee1ca803b8e7600ee2d0803b86fa00ee55d803b807601e63a980798e8a01e603c86c0807710ac01dc42d007710a401dc26100772aec01dc27f0077196c01dc3fb0b0d00d6006803581e200d61538035810600d6006803581e200d63a780358bd600d65588035806a00ee2e5803b8e8a00ee4ee803b807602ae56680ab884602ae55c80ab815602c655d80b18f4e02c613880b1816202ce21f80b382d202ce268858281632ae4058cabb01631e9c058c5f101630274058c23f01630fa4058c73b016306541f840ab959a02ae0558aba807700d401dc7450077003401dc0f100771d3c01dc13100772a5c01dc5eb00772ac401dc5f10077179c01dc09d007701bc01dc39500771cec01dc37700770df401dc5810be500d60418035801a00d607880358e9e00d62f58035956200d62f880358bce00d60588035959a00d63318035884600d63778035957200d655d803587f200d63d380358e4e00d616f803584da00d60a8803589a200d611d8035806a00ee55b803b88f600ee090803b856600ee561803b8e0600ee01d80b3850202ce14180b38b6202ce35680b3880202ce1a780b38fd61fca01ac0f1006b17ac01acab1006b027401ac23f006b138401ac4db006b1fcc01ac2b3006b20dc01ac7eb006b00d4059c60b158502c63a780b1952e02c627180b1944a2aea006cacb001b1d640064079813a01e62f58079956201e603780798e7601e656180798b5a01e63a780798be201e62f380798f3201e61eb80798f1e01e6221807985be01e6294807983d201e6515807881570274055c5eb01572ac4055c06f01571cec055c5f101571384055c0ab01631344058c4cf016320bc058cab901630f5c3e240ab86fa02ae1bb80ab80de02ae28580ab86aa02ae2e980ab877a02ae1d680ab837a02ae25080ab894602ae22d80ab8bbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac1d54059881a016643180598da201620d1c1210f5d068609e81a196a614620cccab7033303ec0ccc10f0a7d060e38f8110800318d4000c00103071a5c713407f8b42177200fcabd003f1e5c03f401b84ca006e037801b826a006e095801b89be006e1fd801b83ee006e562801b8b9602ca00cc01f00330da400cc469003335a400cc0150033178400cc5ff0033002c00cc0c1003313ac00cc35300330d7400ccccd003333ac00ccd0300330cb400cc51f0033359400cc5b30033183400cc30900330d3400cce050033186c00ccce5003333fc00cc327003318bc00ccd61003311fc00cc36f00330c1c00cc6270033380400cc3030033385c00cc01900370c1400dc47d00370bbc00dc52d00370d6400dc1830037006c0cccc2f033330c40ccc607033318240f1418b931e062e4d182e283031e5c01a4179957a05e638c81798f460cea0b9c12d02e712f40fb4161817e1e120a2c2650bb5035e06a80d795e2035a0a1c967028716a435e413584ca04d6095857c81c3038409ac0e501a904c613281f6819f2af4067c1eb019f0e64067cb630f21031e13286a0816f099405bc6a1016f176c11b409186a60d72047c135024502265628089934e1b7203ecacd00fb0704288407184de033a033c35100cf0d4c033c35d00cf3334033cce500cf33fc033c4ed00cf33dc033c35900cf1e0c033c18300cf315400d405784ca1fda02ac8e9080900e612f85da805b26ec269402787e6009e2548027958a009e1fd80b280470ddc1b54021958a00864d380218b92094a008c35d002331ac1a9400d95960036008800d8bd60036558800d801a0086562802180e2008604e80218262008612d8011802200860108023957a008e29980238bd6008e00680238f42008e1528023958a008e55880238702162a008c01100472aa455e40118022008e0108023957a008e29980238bd6008e5588023801a008e562802380e2008e2f880238bce008e04e80238f42008e3888023854a008e32080238702008e18b802381ae008e1998023879e008e02b8023870e008e2308023957a008e29980238602008e2528023811e008e04480238ab6008e56680238532008e05b80238542008e15183a680230034008cac500232af4008caab00230c5c008c38100232a5c008cacd00231e84008c021002314cc008c5eb00232ac4008c071002317c4008c5e700230274008c14300232adc008c14500231184008c0390023008c008cabb00230be4008c2ed00230c04008cac300230b1c008c011004f07ac013c619004f1f94013c0d7004f1bd4013c43d004f174c013c55b004f12ac013c42d004f0f8c013c659004f1afc013c76b004f1cfc013c671004f0aec013c6830885004655d801188c2004618b801187020046558801180e2004625280118ab600462a980118112004604880118bbe00462238011887a00460d6801185ea004602a801181de00460338011805a00460be801180f6004603e8011959e00460638011804e0046008821c828b2adc0a2c317028b2af40a2c533028b09840a2c719028b1e940a2c1eb028b10f40a2c55b0945050e0068143958a050e18b8143885618c208bc1eb022d04c607882bc822f0e0427040218042045e006811790aa2b12086c641021b1c64086411581ca045613982dc814f1424053c0a70a2503260648abc8223190408640c98c821312051c131157901fe0b98abc804317ac010c00d00432aec010cab100432b14010c3810043008403fc83900ff07ac2c54023958a008e235802385860be2010c00d00432b14010c38100432af4010c09d004317ac010c5e7004317c4010cabb0043050c010c11500432aa4010c7a100432ac4010c02100471c8c011c3990b1500865668021801a008656280218702008604e80218bd600862f380218be2008655d80218286008608a8021957a00863d08021956200860388021956e008608d802183c2008656180218042008e0a2802390fe008e46080239572008e26780238146008e011807f883601fe1dd80c8804710b4011cab700472ae4011c1e100472ac4011c86300470114011c6d100470584011c74100470884011c2c7004701fc01140a3899e028e05780a381461422010cab7004310ac01040c9958a032622a884a80430274010c5eb00432ac4010c00d00432b14010c07100432adc010c1430043046c010c1e100432b0c010cabd0043179c010c5f100432aec010c11500432aa4010c38100431e84010c021019307ac2c54021956e008608d8021959a008655e8021958a00861c5802189720086388802195720086417802190be0086057802182de0086282802186b600862b88021827600860298021819200860d68021822200861e1802181ae0086010811784e61a22088cac502230bf4088c2f9022306040884115958a0456558811580e204560c5811588c2045655e81158f4204561c081158162045618b8115904e045617e811585f204562528115822e0456561811582f20456163811585c2045617a8115822a06660d6819982f606660be819980f606660cc81a1959a068641c81a18f56068651281a183d6068632081a18f12068606b81a18ba61bd20ccc38103332af40ccc7a1033306840ccc1eb033319040ccc0d703331bd40ccc1990347174c0d1c7a703471c9c3c741a18332031e55e80c78f42) (ReplayFast.packedGroup 6 0x15600b8055957601560b880558f2e015613980558502015619d8055957201565668055905e01562998055815e01562848055814e015641d80558a6a015614280558872015608a805584ca0f4a00bc0f1002f00e400bc01700ab046402ac25b00ab2aec02ac17100ab1e5c02ac05500fb2b2c03ec2b300fb02dc03ec09d00fb026403ecab100fb2acc03ec64100fb0a9403ec08900fb2ae403ec70900fb1fa403ec3df00fb29ac03ec07d021b2b14086c259021b105c0d6408995660226320823e802f2acc00bc0f1002f00e400bc017011305c4044c25b011309e4044cab101132aec044c79701130154044c2b3011314cc044c089021b23c4086c8ef021b2b14086c10d03831c7c0e0410d8a6604362a8810d8c82043612d810d9596043613c810d95620436215810d8a1204361f9810d89a204362a9810d959a0436041810d821a084612182118bca08461728624811314cc044c64101132b2c044c7970113197c044cacd01131fe4044c71f01131944044c5090113154c04440179566005e2e580179596005e55d80179076005e0b880178b7a005e56680178f2e005e02a801781e2005e0b880178c82005e477801784b6005e01c80179576005e3cb80178846005e15980179572005e29980178ff2005e13680178c3e005e3288017802e0bfa0e0c6410ff105c655e817181e205c203ecab300fb142403ec4d100fb084403ec27700f9005e3248017802e070639b830c821f043c0e0c201038301b40b74171957a05c612d82a6807300e456541118c66034a051c171159900e655b8039957600e601c80a3828e028e3cb80a3814604463918111822207062138ab282232aec088cab7022300e4088cab90223051c088c0a30223096c088c72302232acc088c11103832b340e0c0f10845029605281c1838e0c6a03ec8ef00fb09f403ec27f00fb0ab403ec08300fb01f40e0c90709fd00e655d8039828e00e63cb80398072070655981c1957607063df81c181e2056201ccab300730c1c01ccab70073051c01cc71900732aec01cc7970073190401cc1c1007304ac01cc0391561070613281c18ce6070656281c191e2070611b81c183ee070640e82c680732adc01cc1470073099401ccabb00731e9c01cc79700731efc01cc6410073015401cc2f30073208401cc5a3007304bc01cc3050073207401cc2c7007300e40e0c1fd038316ec0e0c20903830704184c9db061309b42b841c1956e07061f481c183820c2641486c0860f2aec183c147060f1e5c183c7a7060f1fe4183c64115650bce55982f38b460bce0f582f385e60c1e2f6823e85e72acc179c5a305e50c16095830595620c1612d830590760c160f7830591d20c16477830585e6176a180c6e302a10bce0f582f385e6166a17fc26d05ff15c417fc7a905ff011417fcb4505ff2ac417fc12102cd0bf6216878c82b705dc0adc15f095101760ad805c8113128c044c3f301130c74044c0891585009e2e58027896a009e223802685f30be455e42e588560b961f982e5808a0b962d282e58c9a0b961728ac285f31e8c17cc719084d0a3614682e285e7179411f42ef8c721ed2098c12d026312d409840919ab2024606080919a1a024616180919ad202462f0809189d6024604882ef999a0bbe67282ef9a0a0bbe15e82ef9aca0bbe2d982ef8c260bbe0df82ef87820bbe6ca8018858f063c55940a3956e028e05182c795960b1e559801b9572006e320801b80360b1e42882c7831e0b1e56182c7903a0b1e21482c78b960b1e00b82c78e5a0b1e26782c7958a0b1e56682c783022aea00dc64100372ae400dc7190037099400dc2d30037072400dcabb00371e5c00dc01b058f2ac4163c2c705df2894177c52505df0bcc177c2ef15890bce2038572858f0994163cacd058f133c163c7fb058f06d4163c603058f0b1c179c2f315890b1e47882c789c60b1e2b382c7858e0be640e82f98542205a179c46105e719cc179c43505e705fc42942ef862e0bb603a82ed88c22162172c44f09810b1e2e582c7885a1422051cab301472ae4051c26501472aec051c79701470b1c051c0f101450b4e09682d3896a07da168c53303690b1e3cb82c782220b1e21382c788462b32161c621058503060608ce885870da423442bd865a147a05fcab5017f02fc06a423d847a201a125c24b159509d62688274857319f437042b58c9e2ada14bc0dd052d0a461488abc8433086455a41a383462ada0ccc0f70331050e0a18ab6826f1e6c09b40af815e2b2a086c795021908b62e58860845308b41144007949a001a156c27d10810aae45d87e284e31c64345425784ae09c2152c5a30b4d06860d08ab281af035c55a42a38e762ad2150c34b15950a761e38acc85371d9456142998a660a9214ac4c715950a463d382918f2e0cea094c72302532adc094c71f02530114094c5a70253059c094c44b02532ac4094c06f025109ce3d3827284c7098c55b42818f5609ce3cb833a84c71a1c2184253957208fe559823f834208fe30e823f916e09b2110c6e5044306140d741118f2e044210cc075057908263cb824083d32aec0f4c79703d328ac36c41e3825e078e08c86c083c30fec0d341c38232070e35581c383f6070e1ab81c3841215620e0c3570383082410d41bf86160ab20dec0cd034d06ce0ba881e835b01d40d6c1a7035b)) (q (ReplayFast.packedGroup 6 0x13cc0e041998c2e1c2a0bec11902fb2ae40becacb02fb12dc0bec4cf02fb2aec0bec79702fb108c0bec16102fb16140bec4e90ab9058634a833a828f2adc0a3c457028f06640a3c2ad028f0cac0a340d183620346068816182fa0582157c3cf055f0a2c157c325055f2b0c157c5ad0cc10ab622382ad894a0ab622685ee854301d426142878f2a111213fc7a7157509e62ae8279888e0a7213bc6d50a3500ae032802b836200ae01580d084d70804135c0d504d703842e641c1838215a20b9c11902e70e0c0b9c26b02e7117c0b9c06302e72ac40b9c19102e716940b9c42d02e720b40b9c17304ef12f413bc32904b300c42a040a381460de211fc4a3047f08fc25042538f2e12e2121ca2504871eac205423f88b6111a06dc38101b701d406d4211802e01020f2c31705d90706210821282e30fec0b8c99b02e30fdc04d414b896e052e2e5814b802e052e3cb814b8fe6052e1ef814b87a2052e51282ea828f134c55d4123834a138208ec79707b102a629a80a98f2e2aea043c15d0461020e0b7808382ce020e04383ee80e3168c038c7b70569015655b80558b5a11ba00bc01700ab2aac0a340178246005e02a8017802e01c638c8146802f048c00bc055002f2acc00bc01700e309ac038cacb00e312cc038c14b00e30c641f1405580aa01c60418aba80ab005c02acacb00ab12cc02ac05500e301c4054cab301530a84054c50701532b0c054c2ef0669020e2688083802e020e56580838966020e02a80838246020e135808386be020e558808380e2020e04f8083812e020e55980838b46020e04e8083810602a616e80a989b202a626680a98152047645b861c8107005c041cacb010712cc041c0550107048c041c14b010709ac041c35f01072ac4041c07101072acc041c083023b168c08ec09d023b001408ec171023b0bdc08ec48d04a5020e5658083903a08fa038c01700e309ac038cacb00e312cc038c63b00e30d7c038cab100e3052c038c42d00e3090c038c08300e30bbc038cb2900e32acc038c81700e32b14038c46d00e301c408ec541023b05fc17b40839576020e121808383ca020e00b80839596020e259808384d6020e0fb8083825e020e09880838c76020e0fe808386be020e55880838296020e091808380aa020e283808389a2020e08e808385c2020e229808382e2020e2a080838a1e020e0bf8083959a020e21a80838356020e562808380ee020e55980838b46020e04181c18422070655c81c1815207062d781c1916e0ffa041c1230107005c041c26b01072b2c041c4b301070d7c041cab10107168c041c055010704c4041c63b0107052c041c50701070474041c2e10107114c041c5410107143c041cacd01071494041c4d1010707dc041c12f01070bec041c33d010702a4041c80d01070704041c15d01071f4c04142438706005a11fc389047f2b1411fc42d047f10a440b4211838e1eea0f2c01703cb2b2c0f2c4b303cb09ac0f2c1f703cb052c0f2c42d03cb13d455941c1802e070613581c19596070625981c183fa070628381c1840e0aba0a5cacb0297005c0a5c4b30297052c0e0c78d03830f14258414b80aa052e00b814b9596052e259814b8f1a052e177814b8246052e163814a82e3114c28b414b8246052e0a581718e46051a0a5c01702972b2c0a5c4b3029709ac0a5c1f702971e340a5c12302972acc0a5cacb029713d40a5c96702970d8456141239566048e00b812384d6048e56581238966048e55b812384f2048e558812380aa048e40e810d956e0436063810d823204360fd80b7813a02de0f280b7854a1872044c795011320bc19d407d81ce034a02ac01700ab09ac02ac2e907e900e655c80398f920b8a00ccc6b0031009e38f82868037052c00dc8110811005e01c80179596005e2158017802e006e1fd801b8072006e02b801b8942006e00d8027878a1e3200dc0390037005c00dc05700370fec00dcacb00372aec00dc17100371e5c00dc5cb003712d400dc055003701f400dc3db0037099400dc11900372b1400dc5cf00370fdc00dc09b003700d400dc4e300371adc00dcacd003728b400dc027003701ec00dc2010037027400dcab30037022400d407d802e01f637c805580aa01f655d807d82e201f63cb807d884e2aca02ac01700ab03c40ac40178072005e56580178856005e02a801783d6005e00b807d959601f655d807d82e201f63cb807d80fa02de28480b7905e1c4203ec0b700fb2b3403ec01700fb2b2c03ecabb00fb05c403ec79700fb172c03ec4b500fb02cc03ecac500fb043403ec07d1565043655d810d80aa043600b80ce816f015405bc1eb016f005c05bc525157501565598055802e01565658055957601560b880558f2e015601c80558c82015602a80b7897202de55c80b7816e0436215810d80720436565810d957604360b8810d8f2e0436284810d89a20436267810d959a0436269810d944a04362b9810d958a04361ed810d95960436284810d89aa043638f810d87e6043623b810d824604360cd81fa816f2aec05bc171016f1e5c05bc039016f172c05bc4b5016f0f7c05bc0b3016f289405bcac5016f2b3405bc42b00fb2aec03ec17100fb1e5c03ec64100fb12e403ecab900fb00e403ec3db00fb0be403ec71f00fb0fcc03ec47900fb11c440440558072015656580558856) (ReplayFast.packedGroup 6 0x3a7c048c20101230704048c1b70123162c048c26b01232b0c048cab101230f3c048c3d101230c94048c36301231ce4048cc450123257c048417d959a05f6565817d896e05f625a817d839205f613c817d899e05f6223817d840205f62b4817d87da05f6095817d8aba05f6561817d956205f6001817d8a5205f607d817d885a05f617b817d832205f622884a481f7144c07dc3b30945037601280dd956e037655980dd8f2e037656580dd896603762e580dd802e037610c80dd958a037608e80dd8302037606e80fb957203ee13980fb82b203ee3f980fb836e03ee2c580fb958603ee55880fb8b5a03ee13180fb8e1a03ee35f80fb8afe0fa206ecacd01bb12d406ec42301bb072406ec4cf01bb0b4419d4029892a15a2012c029004b07ac012c0f1004b0374012c85b004b009407dcabb01f707bc07dcacb01f710ac07dc4b301f712d407dc5cb01f7094c07dc2eb01f72ae407dc71f01f71b9c07dc0fb02fb072c0becac502fb06040becacd02fb16140bec44702fb133c2b440258052009606e802581e2009655d802583d600965658025885600962598025896a00962e5802584a6009655c80258fda00960be80258e3e009612a8025958a00960c08025959a00962238025804a02ba06ec02901bb03c406ec1eb01bb0f6c06ecac501bb0374141c28315750ad6174852885072b2c141c4b30507172c141c7970507094c141c18105072ae4141cacd0507133c141c58505071a5438840dd87b6037656280dd8232037601480dd81e203760f580dd9596037625980dd896e037625a80dd8b96037610080dd81ba2aea138c23f04e30f0c14a40dd84a603760c080dd84f22ae2014c0291575023606e8aca80530234014c2710051095618b825584aa0a0e2e882838a622b32138cacb04e3005c138c7a304e3172c138c41104e306dc138cac304e31c64138c71f04e310ac138c4b304e312d4138c11904e31be4138c6f104e30534138c271050714c4141cac505070114141cacd05070b34141c10f0507048c2474029957600a65658029885600a6046802987b600a65628029956600a608c8029896600a625a80298b9600a600b8029830200a65668029906200a6014828387ee0a0e14182b5812e0ad604c82b58b0a0ad61c682b58b6e0ad655882b587a20ad61b182b589e60ad60c882b58ad20ad635c82b58926026a141c08d05072b2c141c42b0507005c141c3db05072b14141c4b30507172c141c18105072b34141c02905071bbc141c11905070fdc141c83105071e5c141cab305070804141c1c1050706dc141cac305070974141cac305070464141cacb050712dc141c4b50507005c141c58b05070074141c0d505071384141c26b05072ac4141c04f050701ac141c3cf05070f44141c7ff050704e4141c32505070d8c141c16f05071ae43a04279959a09e60e48279838e09e20e0cacb038320c40e0c4b50383172c0e0c5b703831fcc0e0c1d103830fec2474029959a00a63cb80298b9600a65658029802e00a60e08029893600a62c2802882fb1e8c0bec28102fb1e740bec08905a100a61e7802987a200a624b8028811b023455d40dd86aa037628980dd81ba0f42062cacb018b144c062c505018b0e94062c13d018b001415a408d95960236215808d818a02360a6808d958a023608c808d896602362e5808d8f2e02360c0808d89c60236566808d945a0236418808d8dde02360be808d8f4e0236559808d86760236203808d85660236211808d8b7602363f9808d850602362c5808d91ea0236558808d84da023617d808d854a023604682fd85fa0bfe04b82ff8dd60bfe1b1814a85fb10ac17ec4e105fb048c17ec01d05fb01ac17ec0830ca90bee13682fb802e0bee3cb82fb8b960bee3f982fb95960bee25b82fb8b460bee17d82fd813a0bf604b82fd82960bf61b1813c85f7203c17dc26b05f719ac17dc3cf05f70f4417dc6ab051b0d8c0c8417d959605f6215817d818a05f60a6817d958a05f6259817d8b9605f60c0817d82fa2b32062cabb018b1fdc062c119018b2b2c062c42b018b12cc062c4b5018b172c062c017018b2acc062c797018b16ec062c49b018b29bc062c1b7018b28b4062ca25018b28ac062cac3018b2b34062c25d018b05f4062c273018b1e9c062c2b3018b108c062c283018b0104062c331018b162c062cac5018b2ac4062c7ff018b23d4062c26d018b0bec062c16f018b0234062c0c5051b1b1c146c3dd051b0cfc146c76d051b1cd4146c28d04710bee56182fb8ffe0bee1fe82fb92ce0bee26e82fb84720cfa179c3bf159500b6414802c82c32b2c0b0cacd02c316140b042ed92ce0bb63aa82fc85d71e5c175cacb05d70cec175c28105d720bc175c7f10d290ba655982e98bea0ba62f285188383172c0e0c72303832adc0e0c71f0383015c0e0c7970383126c0e0c119038105865668161899e05862738160856b09b4156c8f50d850236565808d896602362e5808d8f2e0236537808d944a0236566808d896a023600b808d8382023604b808d8b0a02360a5808d871a023627d808d89e602360b3808d82de02362b4808d805e02360bd808d811a0ab604182ad80ca06c20e0cacb038312cc0e0c5cb03831e5c0e0ca6f038328940e0cacd038312dc0e0c4b5038308040e0c0d70383011c0e0c14b038315740e0c4fb0383))) (q (q (ReplayFast.packedGroup 6 0x136284804d956e013608c804d83f60136381804d82de013616b804d80260136036804d810a01360a9804d83b6013614b804d83be01361e7804d80a20136191804c804b0fcc012c1cb011d00560128015800200560638015802a025630f8ab68123263c048c9a30fb900f6268803d8f7200f60a8803d8ab200f630b803d8d4a0d1a012c797004b0004012cacb004b07f4012c1f7004b04c4012c35f004b031c012c357004b04bc012c061004b2ac4012cab7004b1f1c012c015004b1c8c012c1e5004b2b14012c025007b10b401ec429007b0bdc01ec1e3007b2b0c01ec009007b114401ecab3007b00f4048cab901231e9c048c68701231a3c048c3e90123062c048c0550123276c048c067012309b4048c15101231344048c22d01231f9c048c6a3012309142444067945a019e32e80678be6150201ec001007b07dc01ec12f007b031c01ecab7007b0d7c01ecab1007b2b2c01ec017007b04c401ec015007b009401ec429007b2b0c01ec7ff007b10b401ec1fd007b2acc01ec7c7007b0d5c01ec797007b064c01ec0a5007b16dc01ec0d5007b138401ec077007b057401ec03d00cf0d6c033c50700cf0f2c033c82f00cf0d1c033c3d70a5100f61ab803d8f2e00f613c803d8f560c3a012c723004b2b2c012c1fd004b07dc012c061004b0d5c012c797004b02f4012c509004b1e34012c4d1004b20bc012c7b9004b0d8c012c35b004b0d84012cab3004b0ef4012c347004b0c3c012c6a5004b09e42ac4015800200560638015956e0056565801586be005655880158f8e00560fe801583ee00560308015825e00561ab8015826200563cb80158466005635e80158a1200563c68015802a0096414802585da0096417802586c20096559802582a200963dc80258ff200965618025877a009630787d6802b2b2c00ac509002b1e3400ac207002b0d6c00ac0bb002b0acc140400180022aea008c005001714a456140018002002e078800b83d6002e565800b896a002e3cb800b8972002e292800b8e22002e14c800b9572002e566800b905e002e1d0800b8f82002e0da800b8b0a1f32000cabb00030094000cab700030244000cab300030264000cab10003168c000cacb000312cc000c5cb0003005c000c79700030004005c71900171044005c0a1001719a4005c52100170bac005c1b700170584005c6c500170564005cac300172ae4005c687001701cc53740018b9600065658001896600060128001812200063cb8001956e000655980018132000655880018b4600066228001896e000600b8001812e00061cb8001813a000666d80019e06000625a80019df2000668680018422000656280019c5e000608e8001830200062718001959a00062c28001871a000618e80019586000606e80019b8e000617580018e46000638a80018e42000605180018296000655c80019ae200062e080018b7e000625c80018c7a000663580019c1200066ac80018182000616180019ad2000600a80018bc200062ff8001801600061a8800180220006666800199ca00066828001857a00066b280018b6600063098001837e00063588001802e000674f800180ce000605580019ac2000623f800186e200060b18001800200f601e809586de3652000cac300031bcc000c001012b382404ace01012b0c0c04ace11012b025407ece2901f9052e561814b959a052e267814b853a052e223814b892a052e17a814b8a0a052e386834681bb2b2c06ec4b301bb172c06ec18101bb2b3406ecab301bb056406ec2b301bb09f406ec14b01bb2ae406ec4fb01bb13cc0624091957602460128091956e024604880dd8e320372050c5cb01430094050cab701431c64050cacb014312cc050c5bd0143007c050c99d029d02463cb8091804a024655b8091959602462598091896e024625a80918b96024600b80919566024606e80918e4602460f28091958a02462718091823a02460c08091945a0246566809182fa024655c8091812202860ac80a18fe6028653380a1836e028647a80a1958602860cf80a1885a028627d80a180aa02860a580a187a2028609780a1814209aa0cfc58b033f2ac40cfc4e1033f1c8c0cfc831033f067c0e4c7c303930674254419f9572067e407819f84d6067e335819f879e067e1e8819f8d4a0a32048cab301230374048c02501232adc048c72301232b2c048c4b30123172c048c4b501230794048cac501230604048c7970123138c048ca2d012305f4048cd7101232ae4048c11d01231c84048c7150123336c048cdc7012302440cfc42d033f10a40cfcac3033f16b40cfc1c9033f04bc0cfc1e3033f067c02a41c99596072601281c9956e072666d81c98f2e072606e81c98e46072638a81c98e42072625981c98b96072625a81c983ca072656281c98302072655981c989c6072651681c982fa072655c81c99ae207266e381c98122072627d81c9840207260e081c983a2072603d81c9829607261fd81ae838313c40e0cacd038312dc0e0c4b50383111c0e0c2f7038315a40e0c45103830e4c0e0c82b04d5024656680918b96024604881c18f86070625481c187f607060ce81c18fe61382048cacb012312dc048c01701232b34048c8310123041c048cc6b012316fc048c46701233be4048c4b301233c0c048c0a3012312d4048c1e5012338bc048cac50123) (ReplayFast.packedGroup 6 0x14601e8051802a0146559805183d6014600080519596014655b805185e60146215805186ce014619a8ac2807b005401ec001007b2b2c01ec0f1007b00f455d4033956600ce1b1803380660e9201ec1eb007b1e5c01ec253007b149401ec711007b0a6401ecab9007b2b3401ec82f007b0edc01ec48d007b0b4c22340338c3a00ce00285c6802b005455d40259586009656280258ffe00962d480258e72009611c8230802b2b2c00ac015004b0264012cab3004b2ac4012c033004b009401ec42d007b194401ec42b0a41009656580258066009600a8025813200965588025956600960008025802e009628480258f1a0096417802586c2009656180258b4a0096012803d863200f60bc803d859a00f6562803d862e0a82012c015004b0264012cab1004b2acc012cacb004b0004012c033004b1e34012c361004b2b0c012c5a5004b1424012c82f004b2adc012c03d004b1c7c012c04b004b04bc012404b9566012e04c804b9562012e565804b8f1a012e1b0804b9586012e2d2804b86c6012e04e804b8c3a012e31e804b827a012e38e804b8e26012e38f804b956e012e05e804b8c6e012e002804b8a12012e268804b83f6012e0b7804b86ae012e0cd804b8ab2012e55c804b831a012e34e804b8d32012e136804b89ae012e0258051958a0146354805191ea014619080518a6e163a025c0b10097072c3594025804a14ba01ec015007b026401ecacb007b000401ec509007b20bc01ec097007b0bac01ec04d056500ce00a8033813200ce5588033956600ce04e80338f2e00ce0008033959600ce01e8033885a00ce20e8033885600ce2148033956e00ce56180338b5a00ce1088033958a00ce3ff80338066012e391804b80a2012e097804b8226012e0f1804b8096019e0b5806785ee019e102806788a2019e0d5806790b2019e0c28067864a019e1a380678e96019e1b180678576019e28380678316019e417806780ce01b6294806d83aa01b60eb878e80a32b2c028c41d00a30004028c1fb00a30144036c53300db1e9c036c7ab00db1f0455c4051959601462158051956e014604c80519562014604e8051885201465618051956601462d6805183f601462078051883a01461d5805182d6014633a80518d3e014656280518ffe014603b805181be01461ab80518e42014638a80518e4601462168051812e01463cb805180a201b655c806d8ab201b63ba806d8bfa01b6268806d8bf201b6283806d86c601b61d2806d8fce01b62a2806d800a01b610b806d856201b6335806d95a201b6171806d831601b647a806d908616e2028c09900a32ac4028cacb00a310a4028cac300a31ffc028c09d00a32acc028c42b00a32adc028c5ad00a307ec028c40f00a31074028c3ab00a301dc028c3e500a30d5c028c42d00a3064c028c48d00a318dc028c2f700a30014028c45100a31084028c22100a31294028c78f00a30d1c028c1d50a5100ce00a8033956600ce5658033807a00ce2148033958600ce2158033956e00ce2d68033800200ce2078033883a00ce2168033813200ce55880338f2e00ce1758033846600ce27a80338d7e00ce0ac8033856600ce01980518cea01460fd805187560146299805189ba01461ab80518b320146515805185b61e2a01ec015007b026401ecab1007b2acc01ec09d007b1e5c01ec001007b2b2c01ec0bd007b142401ec78d007b18dc01ec4d1007b20bc01ec363007b0d8401ec005007b2b0c01ec5a5007b014401ec06d007b1c8c01ec715007b1c8401ec18f007b084401ec13d007b18f401ecac5007b1ffc01ec03d011f04bc047c113011f03d4047c04b011f1ee4047c5c5011f073c047c187011f0c94047c347011f08f4047cad1011f0a6c047c951011f0b7c047c225011f089c047c8f5011f134c047c767011f133c047c20f031500f6558803d959600f63c6803d86c200f6561803d8b4a00f61b1803d8a1200f6268803d83f600f61ab803d811e00f62ac803d807a025634f809581ee025607c809582d60eaa047c357011f2ac4047cac3011f1694047c48d011f1c1c047c7b9011f1e2c047c1b3011f0d1c047c2d90e1901b604c806d956201b6559806d959601b63c6806d86c201b6561806d8b4a01b605e806d8c6e01b6002806d86c601b6284806d905e01b6268806d813a01b63cb806d956e01b608c806d87b601b60fd806d82de01b6375806d958a01b61ab806d841a01b6036808f8ffe023e55c808f8ab2023e1a4808f84da023e34c808f8d3a023e3dc808f91ea023e361808f93b6023e171808f8316023e0b9824080a30054028c09900a32ac4028cab300a32b2c028c00100a31e34028c36100a32b0c028c5a500a302f4028c63700a30014028c36300a31424028c82f00a3025c028c5b700a30274028c79700a30bac028c15900a30acc028c04d00a300cc028c7f900a30844028c13d00a318f4028c63f00a32b14028c73900a30bb4028c95f00a30144047c08f012b07fc04ac12f012b044c04ac16b012b1b1404ac7b9012b034c04ac4dd012b0b6404ac5d3012b28ac3c4408f958a023e268808f86ae023e103808f9572023e2ac808f84da023e0fc808f91ea15e2028c4d100a30464028c1c300a307ec028c20715710136558804d95660136565804d802e01363c6804d86c20136561804d8b4a013605e804d8b6e)) (q (ReplayFast.packedGroup 6 0x28634380a18d1a02861f480a183ca028625280a1900a028656280a1864a028611c80a18e8202863a580a18122028604380a18ec6028603b80a180fe02862e280a19476028627280a181b202862bc80a1957602860c280a1844a02860858700812b2b3404ac7c3012b044c04acacb012b128c04ac055012b0b8404ac4cb012b1bf42854083811e020e00d80838002020e54b8083959a020e5658083899e020e0c98083814a020e283808386b6020a047c01b03ed00ee566803b888e00ee170803b836a00ee2b4803b88a211ca00dcacb0037000400dca9700372b3400dc03b0037132c00dc4f10037006c047caa9011f12d4047c113011f111c047c2e100ab1144254403b8076015600d80559596015625a80558002015654b8055955201560898055959a01565658055888e01560da80558ad20156239805581f6015622882f6807700f401dcab30077006c01dc12f00772b2c01dc4b50077172c01dc00100772a5c01dcacd0077005c01dc03b00ab023c02ac44700ab025402ac42d00ab10ac02ac42900ab13ec02ac2f700ab2b0c02ac6f500ab002402ac5ad00ab2b1402ac05501431b04050c687012102560008095952e02562b48095955203ea047c113003500ee00d803b957200ee089803b800200ee54b803b959600ee55d803b807a00ee559803b803600ee097803b896600ee25a803b8b9600ee566803b955200ee5b3803b802e00ee223803b836a00ee2b4803b8a6600ee07d803b885a00ee215803b885200ee27d803b85ee00ee561803b8dea00ee095803b801200ee2d6803b958a00ee558803b8d8200ee0be803b88a200ee3ff803b945a00ee1fc803b894a00ee4d1803b864a00ea041cacd01071574041c7c30ad1006e565801b896a006e01e801b8002006e54b801b959a006e554801b96ce006e100801b9566006e00d808383d6020e07880839612020e041808f89e2023e267808f8996023e55c808f811e025613f809583a202563d2809585c2025638c83f6811f0004047ca97011f2b34047cacb011f133c047cab9011f1334047c4f3011f1344047c03d011f0d5c047c4b7011f2d9c047c017011f1574047c2dd011f0f54047c005011f0c94047c31d011f0c5c047cac3011f2b14047c5ad011f2aec047c7a7011f2114047c645011f0544047c559011f14a4047c26d011f1a9413d408381e2020e0f580839596020e25a80838002020e54b8083959a020e55480838106023e0e8808f888e023e0da808f8ad2023e07d808f88e6023e22882f681070004041ca9701072b2c041c4b5010712dc041c01501072ae4041c03d01072b34041cb6701071574041c56901070a14041c44701071e94041c07b01071c64041c1af0107170c041c49101072ac4041c5130107168c019401b8002006e54b801b9552006e565801b8402006e25b801b896a006e566801b802e006e00d808389e6020e2788083899a020e26580838046020e16e808383a2020e223808385c2020e22884a880cf183c0cc401b8002006e54b801b9552006e565801b8402006e25b801b8036019e028806783a2019e0e08aca80a32b34028cacb00a3005c028c55d00a300a41c64015959a00560e38015838a005200dc03d0037000400dca9700372acc00dcacb0037080400dc357003712dc00dc4b500372b3400dcb670037005c00dc8310037144c00dc36300370d8400dc29f0037014400dcac300370bd400dc1d1003701ec00dc1c5003716dc00dc55d00370b7400dc38d00372aec00dcab9003710f400dc56900370a1400dc00500370c9400dcac50037124c00dc1af003702fc00dc2570037020400dc70d003708d400dc2f100370abc00dc63d003718fc00d403d800200f654b803d959a00f6565803d802e00f655b803d885600f6418803d807a019e04e8067812e019e04c80678b0a019e31b80678b6e019e55980679562019e002806780ce020e17980838a12020e1b380839586020e26780838b4a020e55c80838c3a020e09e808383d6020e3ea808384da020e1c68083887a020e4018083864a020e18880838646020e562808391ea020e3618083949a020e387808380ee020e0698083809e020e05c80838232020e02680838106158a033cacb00cf2adc033c01700cf0004033ca9700cf2b34033c42b00cf20c4033c03d00cf18dc033c00500cf0264033cab100cf2acc033c09700cf16dc033c58500cf0274033c1ef00cf019c047c1eb011f01b4047c4f3011f133c047c3d5011f2ae4047c31d011f2b0c047c5a5011f0ad419a406d956601b623d806d8a2601b6561806d86c60cd2033cacb00cf12d4033c5cb00cf2acc033c01700cf2adc033cacd00cf10ac033c83100cf16dc033c3d100cf0a2c033c43d00cf13cc033cac300cf2b14033c56900cf1694033c47100cf031430a403d956e00f6350803d959600f6000803d952e00f6554803d896a00f2028cacd00a3111c028c56900a30eb4135403d959600f655b803d885600f6566803d821e00f6223803d895200f6228803d85c200f6265803d81f615a200ac4471091000656580018002005600a803d81e200f601e8051883a014655d805183d601463cb805184a6014629280518e22014614c8051957201465668051905e01461db8051891a111a01ec051007b005401ec1eb007b00f4033c2c700cf0d8c033c0010f19) (ReplayFast.packedGroup 6 0x1c60048071803601c601e807187f601c64c78071934601c60288071802e01c654b8071959a01c625b80718d1201c607380d480a32b2c028ca9700a32b34028cb6700a30d5c028c00100a3180c028c4b500a30ddc028c05100e32ae4038c3e900e301c4041c42d010710a4041cac301071ec4041c6bf01071f44041c1af0db101c655c807186ae01c641880718b6e01c60e88071957601c622380718f4e01c62558071843601c61de872880a32b2c028c1c700a30714028c4cf00a30e94028c51300a3107c17b402b959600ae00b802b870200ae18b802a807b000401ec603007b00ec01ec797157500ee565803b896600ee2e5803b8ace00ee271803b8b4200ee2958ac48037002400dc00100372b2c00dc4b30037180c00dc4b7003712d400dc5cb0037005c00dc03d00372d9c00dca9700372b3400dc03b00372b2c00dc42b00370fec00dc01b00a3173c028c07b091d00f6565803d885600f6004803d800200f6259803d8c0600f62e5803d829a00f6562803d89c600f63cb8aba80130084004c00100132b2c004c4b30013180c004c5cb0013005c004caa90013002401ec03d00a304bc028c12b00a32ac4028c7c700a30144038ca7100e31684038c1b700e32b0c033c9670c8501464e28642807b000401ecaa9007b1a4c054402b81b600ae023852280432adc010c11900432adc010c00900430004010c02100572d9c015ca97005700ac566403b94d200ee2d0803b807200ee02380d48073168401cc6890073039c06a401b802e006e1fd801b934e006e562801b8702006e18b801b803610f2015cacb00572adc015c42b005712cc015c603005712d4015c5cb0057005c015c10f005705bc015c70300570054015c23f00571bbc015c02f00570fec015c15f005729a4015c5a10057048c015c02b0073035401cc04f027100865658021956e008600480218856008625a802180020086054802187f6005200dc54b09490056254801582ee084a004c00100132aa4004c7f7015100065658001802e00060008009952e00265668009807a00260048015813a005604c80158b0a00565598015956200562d18015802a006e00d802183d6008658480218c3a008628c802186c600861ea8021863a008656180219176008601d8021957200861368021800a008631b8021899a00862b48021892a142a00dc0090037025c00dc09f0037000400dca9700372b3400dcacb0037005c00dc0210037014400dc4f70037133400d40218002008654b80218012008604f8021812e008600a8021804200e655c8039813200e65588039802e00e65658039959a00e61c68039863a00e65618039862e00e656280398ffe00e61928039807a00e655980398b4600e604e803996ce00e605e80398f1a00e628480398c6e00e62db803986c600e6019803989a200e60028039868e00e63af8039827a00e62ce80398faa00e631e80398c7e00e64af803992a200e6136803991ea00e60338039947600e652680398e1e00e62bc803980ee00e62e28039844a00e60698039957600e656880398ba600e601c80718dae1c02010cacd00432b2c010c4cf004301442844015807a005600480159566005604c8015956200562d18015802e00560008015952e005656680158b0a005604e801596ce005656580158b960056259801583de005600a802183d6008658480218196008630e80218a3200861b1802187aa008618e8021862e00865618021958a008645d80218076008655c802184da00860108071957601c60d3807187f60fe201dcacd0077133c01dc29d0077125428240159566005604c8015956200562d18015802e005656680158b0a005604b8015813e005604e8015959600561c68015863a005618b8015958600565628015802a00ee55c803b807601c6278805080772b2c01dc5cb00772acc01dc0970077027401dc0170077031401dc831007713cc00dc0230c6d005600b8015959600565668015871a005618e80159586005618b8015958a00563ff8015864a00562598015896a00562e58015956600562d18015899e005655d801582960056142801580a200565158015931e0056282801594d200561fc80158ebe005609e801591ea005612387d8801300f4004c00100132a5c004cacd00132aa4004cacb0013006c004c08f001304bc004c083001307ac004cab300130054004cab9001304b4004c095001310b4004c42b001310a4004c40f00130f8c004cac300131c64004c71500131c84004c12b00131f44004c5ad00130794004cab100131b04004cac50013044c004c7c300130ba4004c68700131a34004c68f00130244004c2f7001300ec004c00900e31144038c4d100e301c4050c4a5014307f4050ca4f01430c94050c34701430d5c050c579014314a4050c151014317e42c64015959a00565658015899e00560fe80158a0e0056245801586b60052041c08f010704bc041c03d01072b2c041c08301431c64050c23301430004050caa901432a5c050c01b0143023c050c12d0129020e000808396ce020e5548083807a020e00d8083811e020e04180a19572028609680a1825e028654b80a1959a028656580a18d42028609580a1822602863e180a19562028604a80a1885a028621480a185ee028656180a18012028622880a18b52028635e80a183c6028638a80a18e42)))) (q (q (q (ReplayFast.packedGroup 6 0x663d380198f4a006638c80198e2a006639080198ce600661d58019883e006656280199c5e0066061801998a6006201ec4f1007b12dc01ec4b5007b071401ec1c7007b0bdc01ec447007b157401ec2cb007b1e9401ec719083d00ae004802b959600ae259802b8b9600ae000802b8c0600ae271802b90b600ae3398ac4804b10ac56540158012005600a8025804a00ae3cb8aba804b0464012cab7004b2b2c012c4b3004b12d4012c5cb004b0004012c603004b2174012c02500572b34015ca970057138c015c85b005707945624025822600965658025896a00963e18025894600961e18025852a009602a82e0802b0054012c7971575005600a802584020096004802581e200960f58025804a00ae66d802b805600f6566803d952e00f62af871080572174015c02b007b2ae401ec5bf007b35c401ecacb007b12dc01ec831007b041c01ec467007b12cc01ecf03007b12d401ec0f1007b07ac01ec001007b3be401ecabb007b365401ec4b9007b1e9c01eca97007b1e9401ec0a3007b1c6401ec715007b1c8401ec673007b107c01ecac5007b38bc01ec019007b03e41384019802e006607880199b8e00666ac8019818200666868019858600666b480198bc200663088019837e006662280199d3e0066170801980f6006667a801880572b2c015c4b500570714015c4cf0057111c015c51300570f0c2514025802a00965658025896600962e58025800200963018025804a00ae0a6802b958a00ae271802b952e00ae566802b801200ae565802b805600f655c803d906200f60a6803d958a00f6559803d840200f61ab803d896e00f625a803d961200f6078803d83d600f6000803d957600f63d3803d8f4a00f63c5803d888600f638c803d8e2a00f6390803d8d4e00f635b803d8d7200f60dc803d883e00f63b9803d8eea00f6268803d8bf200f62fe803d88f600f6289803d95a200f6561803d86c600f61e1803d90d200f63ae803d8bde00f62e8803d844a00f62cc80d080571fb4015c0af00570f0c11f4015802a00ae3cb8aba802b2adc00acacb002b12cc00ac4b5002b172c00ac001002b180c00ac009002b009400ac14d002b2b1400ac10f002b0054015c4e30057057c015ca9700570b84015c271159900965658025800200963018025955200963fb83de80430c5c29140098012008600080219596008600b80218d42008655b8021804200960978025825a00960958025822600965588025805600960db8025958600962d4802580a2009601e8025885a009617b802583c6009635e802582fe00960af80258e3200960f28025835600962b68025958a009603b8025864a00963ff80258b1200960ae80258e9600961028025804a019e15d818a807b002401ec017007b000401ec6a1007b2adc01ec021007b00ac01ec03d00cf2b34033c0eb00cf180c033cabb00cf1e5c033c7ab00cf2b2c033c1fd00cf1e34033c35700cf0d6c033c0bf088501460338ab6807b2acc01ec12b007b2ac401ecacb007b06dc01ecac3007b1f0c01ec0e9007b0d8c01ec4e1007b067401ec4ad007b12a401ec967032100ae004802b804200ae095802b956200ae089802b825a00ae097802b959600ae350802b956e00ae000802b8b4200ae1c0802b958a00ae015803d885a00f6214803d85ee00f6561803d82fe00f60af803d8b5200f63ff803d83c600f635e803d8c8600f638c803d8ada00f60d5803d864a00f603b803d8e9600f6387803d8b1200f615d803b840a062a015c00900570084015c00100571a840154039870200e65628039955200e64cd85f2805704ac015cab10057044c015c12d005704bc015cab700572b2c015c78d00571424015c36100570ef4015c1dd00572b0c015c4a300571c8c0a14021801207da00dc41f003706bc00dc07b05ed00260158009803600260048021804200e60008039959600e625980398c0600e625b80398b9600e600b8039825600e65588039807600e65b38039952e00e65348039959a00e62d0803980fe00e63e18039807200f60db803d800600f601e805189c201460ce80518b2601462548051864a01462168024807b1184028403b959600ee015803b800200ee301803b87be00ee3cb8aba8057006c015c00900570084015c00100572b2c015c6030057005c015c3fb005700ac01dcb6700772a5c01dcacd007704ac01dc7c300772ac401dc7c7007700f401dc1b700772b0c01dc05100772b1401dc98f0077268c01dc7ff007712a401dc42d007700ec55940519596014600b8051862e014637a805189f612aa01ecacb007b2a5c01ecacd007b04ac01ecab1007b1f1c01ec7c3007b2d9c01ec3fb007b180c01ec381007b2b1401ec98f007b268c01ec4a9007b10b401ec429007b2b0c01ec7ff007b2acc01dc1130077046401dc12f007713d401dc6c100771f4401dc2c1007703fc01dc3250e9500ae015803b8f2e2aea015c0010057180c01d401b9596006e259801b807a006e54b801b959a006e5b3801b8402006e000801b8c06006e25b801b8b96006e00b801b803600ae534802b8b4200ae0dd80388037000400dc201003700ac00dcac5003700f400dc01b00a30024028c02100a30fec028c9a700a3263c028c9a300a30144038c0710107011c06a4071804201c65658071800201c61008071805601c65628071934e) (ReplayFast.packedGroup 6 0x167400ac559002b054400ac78b002b110c00ac1eb002b18f400ac63f002b085400ac26d002b06e400ac0d3002b148c00ac43d002b200c00acad1002b01dc00ac325002b2b1400ac75f002b089400ac8f50efd00460058011959600460fd80118a1200461b380118012004604c8011956200465598011812e0046086801182de00460f58011841a004655c8011957600463d380118f2e004602680f280170004005c60300170024005c09900172ac4005cab30017025c005c09d0017005c005c0110017168c005c02100170054005cb6700172a5c005c7d100171f94005cacd00170b1c005c519001720c4005c58500170d8c005c647001718dc005c5b700170f54005c00500170c740054015959600560088015802a00ae259802b800200ae01e802b8f2e2aea010c01100430024010cacb0043172c010c09700430084015cb6700572a5c015cacd005720c4015c637005716dc015cabb00570014015c02b007707ac01dc0f100770b1c01dc84500770d8c289402b802e00ae004802b952e00ae566802b8b0a00ae5b3802b813200ae558802b956600ae2d1802b800200ae301802b812e00ae04e802b959600ae291802b842200ae0db802b87a200ae192802b958a00ae561802b86c600ae3ff802b831e00ae09e802b8ebe00ae3ea802b8c8e00ae123802b855a0b7a010c01100430054010c02100571e5c55d4021959600862598021807a000200ac01500431e5c55d40158002005630180158b96005656580158966005600b80159552005601d80158012005642e801589c600560468015958a005631b801580ea01f2008cacb002312cc008c4b500230024008c09900232ac4008cab300230274008c00100232adc008c02100230a94008c01500230094008cab9002300ac008c7a3002300f4008ca9700231f94008cacd002301b4008c61d00230ba4008c8310023150c008c637002310bc008403d8b9600f6301803d89c600f629a803d958a00f618b85d080572b2c015c001005712d4015c02100570054015c02500572ae4015c00900570264015cab100572acc015c2a5005705bc015cab7005712cc015c5cb0057180c015c09d00570fdc015c1e50057026c015c13f00572b14015c3fb005700f4015cb6700571f94015ca690057165428c40158012005604c8015956200565658015956600560108015854a00560b78015956e00562598015896a00562e580158002005630180159552005638f8015805600563fb8015802a018609f806194de018601e80618fb60186562806180da018603a805582a61f82010cacb004312cc010c4b50043172c010c0010043180c010c00900430264010cab100432acc010c09700430154010c7a300430064010c02100c32a5c030cacd00c320c4030cabb00c3019c030c63700c31e9c030c00500c31474030cab700c3180c030c14d00c32b14030c16f00c30a94030c02500c3269c030c13f00c329a4030c8f500c309b4030c33f00c3018437540678002019e56580678c06019e02a80678b96019e25980678032019e25a8067804a2ae2010cacb004312cc010c5cb0043005c010c4e300430e3c010c411004300845624055956e015656580558966015625a80558b96015600080558c06015600480558132015655880559566015602a8067829a019e562806782de019e1528067802a019e1fb806782e2019e09f80679572019e01e806796ce019e534806791d6019e47a806784da019e55d80678dd6019e3d38067867e018611d876c807b2ae401ec603007b2acc01ec09d007b00f42714055956e015656580558966015625a80558b96015600080558c06015600480558132015655880559566015604e805595520156015805582de01563738055854a0156339805580ae015609f80559572015656280558a6a00f6538803d91d600f647a803d84da00f6375803d8a3200f61b1803d8f9600f641e876c8077168401dc3810077192c538402b955200ae000802b82fe00ae0d4802b8a6a00ae3cb8aba804b056c3734015883e1b9a004c009002b00ac00ac103002b04bc00ac42d002b0054012cab3004b0004012cacb004b1a84012c12b004b044c012cab7004b2ac4012c5a3004b13d4012c1e3004b190c012c719004b0794012c429004b0bdc012cac5004b2b0c012c17f004b057c012c7ff004b15b4012c1ab004b0c94012c025032100ae00a81f680130024015c79715750026004802b800200ae00a802b8d4200ae55b802b90ba00ae0fe802b83ee00ae3c6802b8a1200ae030802b878600ae565802b826200ae0ee84a280332aa41a240159596005625a8015956600560008015802a00662168019803200ae097802b825600ae089802b823200ae558802b956e00ae2d1802b89ea00ae0f1802b8c8600ae38c802b83ca00ae214802b85ee00ae562802b958600ae0bf802b82be00ae3ff802b8ada00ae0d5802b864a00ae1a3802580ee00963a58025847200962c480258576009601d808680330064012c797157500665658019802a006625980199e06006600480199df200660128019956e006666d801990ba00660158019952e00660518019959a00665658019881e006600480198402006625a801981e200660f58019800200662338019807a006655c80199ae200662df801981e200660f580198002006655d80199b2a)) (q (ReplayFast.packedGroup 6 0x2b3400fc3d1003f0e44121401b956e006e337801b8b52014200bc82f0d29005647a82aa80231684008c98f00231fbc15f400b80de002e558800b80ee002e2ed844880030004005cabd0017096c005c0f1054d0006132800080132b2c004c4cf00130094004cab700132b2c004c6e70013072c004cac500130604004cacd001311c4004c0fb053900060088001802a000609780018016000600480018132000655880019566000604e80018002005e56580178ca2005e08c80178226005e55b80178b46005e214801785ee005e561801782fe005e0af801782d606aa00ac011002b04bc00ac00b002b10b400ac009002b026400acab1002b2acc00acacb002b10ac00ac4ef156d004600580118012004604c8011956200465598011813a00465658011802e0046008801596ce005654b8015959a005621580158b0a005655b80158b46005600d80158ca200563f28015802a007e30e801f9612007e065801f86c600ca00dc09900372ac400dcab300372b2c00dc42b00372adc00dc5a300372b3400dc42d0037027400dc5210037005400dc1eb003703c400dc61d00370d8c00dcabb003721140154015885a005604c8015956200565598015812e00565658015802e00561c68015851a0052008c0110037002c00dc00900372b2c00dc01f0037194400dc41d0037103c00dc01b0043032c010c3ab03fd006e010801b8016006e565801b803e006e328801b8012006e008801b812e006e000801b802e006e291801b8932006e00d81fe8043007c010cacb0043002c010c00100431944010c60300430024010c021109d007e00f803b81e200ee0678aba803f2b2c00fc001003f002400fcab3003f002c00fc011003f00ec00fc099003f2ac400fc42d003f148400fc03d003f025c00fc017003f007c291403d893200f600d81fe803f00ec00fc009003f026400fcab1003f2acc00fc00b003f10b400fc521003f000400fc603003f025c00fcacb003f168400fc377003f0e0c00fc3a5003f005400fcacd003f2aec00fc797003f007c01ec15914d500ee005803b88562b2a008c00b00230024008cacb0023005c008c4fb002313c4008c01100772d9c01dca9700772b3401dc585007700ac01dc6510077005401dcb090077032c019c3d5006712640d3402b959600ae214802b958600ae00b802b959a00ae2c2802b885600ae216802b813200ae558802b8ade00ae00a802b83d600ae078802b961200ae3d2802b87aa00ae24a82ca802b005c00ac585002b025c00acacb002b0e3400ac3d1002b12640de4011959600462598011896a00462e58011800200463018011801600460088015802a00ae328802b8e4600ae0f2802b958a00ae271802b8f2e2aea00ac015005703c4015c0cf1575005600580159596005627d8015896600562e58015800200563018015802e005637a8015958a005627180158f2e2aea008c00b00232b2c008c42b156d002e004800b801600460f780119596004609780118f1a00461b18011812e004605e80118b6e00461b08011958600461d28011800200460738011813200465588011956600462d28011813a00460088015956e0056163801583d600560b580d280230464005c0090017002c008c011002b0054015c02b00671f94019c2c700670d8c281402b802200ae00a802b801200ae005802b806600ae015803b83d600ee163803b86c6140a019c01100670054019c71900670004019c60300670024019c02100671e5c55d402b801200ae04c802b956200ae559802b8b4600ae04b802b813a00ae000802b959600ae00b802b81d600ae291802b836e00ae31b802b958600ae071802b81ce00ae1e8802b86c600ae0c8802b81a600ae357816a80430334010c1e10be500560048015802200560058015802a00860f58021858e00861b1878c802b008400aca97002b2b3400ac009002b025c00acacb002b005c00ac38d002b0c7400ac00b002b002400ac097002b000400acacb002b1e3400ac509002b07ec00ac363002b0e9400ac3bd002b0d5c00ac005002b039c00a4021801600860088021804200ae3cb8aba80430e3c010c00100432b2c010c0090043025c010c78d00430e94010c0e7004302f4010c5b70043034c010c07500432b14010c00900430264010cab100432acc010c5a300430004010c6030043025c010c09d00432b2c010c01700431e34010c0bd00430d8c010c36100430e94010c5b70043063c010c13d00432b0c010c0050043039c010c523004300c4010c0d300431ffc010c32500430644010c07700430f94010c0df00431d7c010c9510043073c010c2470043062c010c2df004323d453540118016004600080118c06004600480118132004655880119566004604b80119596004655b801185e600461b38011817a00463c680118a1200460fd80118c6e00462db801189a200461ab8011800a00460738011802a0046008802182de008605b8021841a00860a98021806200863ed80218f9e008655c80218ab200860a880218096008634c80218d3a00861368021835a0086562802191ea00860c58a6a802b002400ac099002b2ac400acab3002b2b0c00ac5a5002b027c00ac001002b025c00ac6b5002b134400ac603002b2b2c00ac017002b2d9c00aca97002b2b3400ac4cf002b2aec00acab9002b20bc00ac033002b) (ReplayFast.packedGroup 6 0x2a013cacd004f16d4013c4c902e900865668021944a00863d580219552008639780218e620086264802189a60086115857680272aec009caa900270004009c7a10027004c010cab700430084013c49b004f009c018cab900631c9c018cab300630034018c75b0063162c33640279552009e55d80278002009e3d080278042009e24d80278796009e24f80278a06009e1ef80278e0a144a010cabb00432aa4010c00100430084013cab9004f1e9c3a84021800200862e58021957600863d080218a06008624f80218796008601c8021944a00865668021899e14f2009c26500272aa4009cabb00270004009c7a100270134009c49b002710ac009c3d100272acc009c00d00270464009c05100272ae4009c29100271c9c009c2b300271d6c009c0310027162c009c06b00270194009cab1002719bc009c021002705bc009c013004d014602880558dea2b12028c00100a32aec028c04d00a310ac028c7a100a3140c028c0af00a32b34028c4b3006900f601e8ab2809f2ae4027c4d1009f2aa4027c001009f1e84027c7b3009f0494027c151009f17d4027c26d009f082c027c04f00a317cc1e8404f89a2013e2ab804f8f66094201fc3cb007f0c7c01fc723007f1b3401fc167007f00fc013c085004f0f44013c3cb004f022c013c05b159d005e56580178e3e005e55480178002005e3d08017871e005a012cab3004b1874012c1a1004b22b4012c367004b074c012c437046d005e5598017802e00960008025804a009e55b802784ca009e55480278f42009e06480278c8220fa00bc025002f005c013c04f004f2acc013c001004f1e84013caa9004f126c013c3cb004f1c6c013c31d15850096559802584ca00965548025800200963d08025804a009e06480278c82009e36f80278a660aca012c001004b005c012c04f004b0994012c99d004b1c7c012caa9004b1e84012c49b004b0f44012c42b004b2aec012c027004b19dc012cab1004b026401240278002009e00680278f42009e3ad80278e4e009e55c8027804e0146018805180ee014637f8051856601463bd80518f0201460d280518a2a01463fc805187be0962018c00100631384018c0d3006307d4018c0e5090d009e19d80278112009e3be802787be1432012c06f09c100660008019801a006603b801980ea00660378196802f000400bc01700332adc00cc66700a1005e55980179576005e13280179552005e00080178f42005e00b8019819200663208019830600660138019959a00662118ab8802f000400bc04f002f099400bcaa9002f1e8400bc49b002f005c00cc67700332ac400cc06f00330264270401786c2005e56180178002005e3d08017809e005e55480178936005e1b18017801a005e55d801784ca005e4ce80178eb6005e39380179572005e00b80198566006601b8019804a006628a8019815a006619a801983ea006624e8258802f000400bc00d002f1e8400bc04f002f1d6c00bc361002f0d8c00bcabb002f099400bc71f002f2aa400bc38b002f0cec00bc287002f1df400bcacd002f006400bc031002f00dc00bc025002f161400b404f9566013e000804f809e0156130802a809f0004027c04f00ab2adc02ac66700a32adc028c36100a30a7c028c0511585013e000804f9576013e38f804f8856013e2e5804f9552013e284804f905e1d42026c5cb045d012e2a48ab880770fac55c400b8002002e559800b801a002e565800b9586002e005803b8cae00ee1aa803b806e00ee012803b956e00ee00d803b8e4600ee2d6803b92ce00ee167803b8c3a00ee097803b822e00ee06c803b89c200ee080803b958a00ee13b85b6806f2b0c01bc001006f003401bc077006f01d401bc06f006f2b1401bcab1006f266c01bc871006f169401bc7ff006f166401bc13d006f1c3c01bc3e5006f1d7c01bc24d006f23d42ea4025958600961aa80258cae00960128037843200de06c803789c200de2168037958a00de2cb80378b6e00de2a28037806e00ee558803b82360ae2012c355004b0004012c00d004b2aa4012c7a1004b0864012c4e1004b2b14012c5a1004b126c012c039004b0e0c012c3ad004b16dc012c99b004b2aec012c9dd004b277c012c43f004b180c012c003004b005c012c32f004b1974012c209004b1344012cacd004b0b7c012c127004b0924012cab9004b15ec012c4bb004b08a4012c045094d002e561800b8002002e559800b801a002e0058025804a00ee55b803b803600ee391803b8b5a00ee558803b859e00ee0ec8132804b002c012c42b1595002e561800b9566002e000800b801a002e0058025956e00962d6802583b200960008025955200963d080258056009624d84e080172b0c005c28f00172acc005c00100170034005cacb00170094005c03b001701dc005c07500170194005c06f001701ac005c00b00971664025cac500972ac4025c0f500971694025c66f00971ffc025c12f00971c3c025c5a100970934025c8f50097035c025c04f00970f44025c0e100970f2c025c3d10097022c025c78d00970234025c04b009b2ae4026c229009b0b7c026c0030751012e0a0816e807b188c01ecb4f0a3100ee000803b955200ee3d0803b805600ee24d84e0806701d4019c05502dd00ae2e5878c804b04643494021825e00863378166803f008c00fc377003f))) (q (q (ReplayFast.packedGroup 6 0x92c016cb0900470fb4011c341104d00860698021854600861bb86ca803f2ac400fc677003f172407a401b86c6006e14f813c802f000400bcab9002f1c9c00bc69f002f19ec00bc0170cd500665618019831600662e880198cc600664a886ec802f0fec32e401386c6004e14f861c80172b2c005c01900172acc005c01300172aa4005c0170017002c00dc1eb0037000400dc7a10037099400dc1190037015c00dc01f0037006c010c8c100432b0c010c43300430bbc010c00d0043009c010c555004308dc010c0330825006e000801b9566006e006801b8092006a00fc001003f1e8400fc85d001500660058019800200663d0801990ba2ada005cacb00170004005cab300170034005c7a100172aa4005c0170017004c005c01f00170084005c0570017008c005c11900170994005c0190017009c005c43300172b0c005c8510015009e0b3802786ce0122011c001004708dc011c1f502890066391801983ce006600c87f88043007c010caa900430004010c7a100432adc010c7230043079c010c7f90043097c010c5330565007e009801f8c822aca00dc42b02cd006629982b280272b2c009c00100271e84009c0130033217400ccab700332aec00ccaa9003314e400cc11900330e3c00cc7a7003314cc00cc1eb003320bc00cc0190037000400dcab30037003400dc265003704a400dc51900370d8c00dcab9003711ec00dc50700372b0c00dc1ed003712dc00dc8bb043d00660008019956e00665598019801a006608c8019871e00660f580198c3a0066132812880272b2c009c00100271e84009c01300332aa400ccab30033006400dc01b003f005c00fc119003f126c00fc363003f0d8400fc037003f099400fc0ad003f12740d3401b8002006e3d0801b9552006e00c801b8936006e009801b86c2006e561801b8036007e2c58ab08033004c00cc36300330d8400cc01915650076268801d899e00760a8801d852600ea00ccac30033005c00cc0010033099400cc11f00330cd40054013802600664cd80198dea2b12009cabb0027005c009caa900270004009c7a10027004c00cc72300332adc00cc019003b126c00ec3cb003b0f4400ec01d003f04bc00fc021003f1e9c00fc727003f099400fcab3003f007c011c02700472b34011c023005b1614016c00b005b10cc016c1a3005b1194016c167005b2ac4016c2e7005b1a04016c02d005f28ac017c583005f134423d402d94de00b61ef802d86f600b6101802d81ae00b60238688804f0994013c001004f1c9c013ca25004f29bc013ca73004f0f7c013c67f004f2b14013c8f5004f23ac013c26d0601007e009801f8e46007e55b801f803a007e000801f8f42007e00c801f9576007e010801f802e007e132801f8f4e007e097801f9552007e24d801f8796007e1e8801f8116007e00f80278002009e24d8027959a009e512802787be009e2c580279562009e3408027804e141a010cab900430074010c12f00430004010c7a100432aa4010c0190043126c010c3cb00430f44010c08b0043004c010c72300432adc010c01700430994010c021003f133c00fc585003f0e7400fc00b003f10cc00f4021800200863d080218032008600980218e46008655b8021803a008655480218936008655d8021959a00863d58021944a00861ef80218b16008655880218d02008601380218856143200fcab7003f052400fc50d003f059c00fc16f003f00bc00fc7e1003f01940a0401d8032007655d801d8002007600f801d8e4e007200fc001003f1e8400fc75b003f0034559401d84ca007655d801d80020076399801d80260076391801d956e00763d0801d9552007600c801d893600761e8801d802e007608c801d803a007e566801f944a007e537801f87be007e00f80218cfe00861018021805a00863b18021958a008604c802190162ac200ec017003b1c8c00ecab7003b2ae400ec3d1003b133c00ec585003b0e4c00ec203003b002c00ec01d0043035c010c4b7004310cc010c03f0229007e55d801f8002007e399801f802e007e554801f8f42007e537801f94e6007e1ef801f8cfe007e101801f958a007e2c2801f91ea008200ccabb00332aa400cc00100331e8400cc9df0033007c00ccab900331e9c00cc727003314f400cc4d10033054400cc019006309bc018c031007328b401cc26d156500c6000803194d600c61b28031849e00c61368ab28033000400ccabb0033007c00ccab900331c9c00cc7a70033004c00cc53d0033134400cc15100330064018c9df00632774018c72500631c5c018caa900631e84018cab30063013c018cacd006317f4018c26d006317e4018ca2d006317cc018c3cb00630f44018c32500630e7c018c03100732b1401cc075007306540694031945a00c647580318b1a00c62c8803182221dc200cc00100332aec00cc01f00332ae400cc72700331e9c00cc9df0033277400cc5cb0033004c00cc72300332adc00cc01700331e8400cc2650033046400ccab3003300ac00cc53d00330bcc00cc4250033134400ccac30033054400cc019006309b4018c1b1006328b403c401f8002007e2e5801f8026007e391801f956e007e55d801f9552007e3d0801f8a7a007e179801f89a2007e267801f803e00c65668031944a00c62f9803187a200c62e58031802e00c6132803185aa) (ReplayFast.packedGroup 6 0x4bc00dc66f00372ae400dcab10037133c00dc01b005f162c017c299005f1a441c2401b8002006e132801b8f42006e3f9801b87f619ea003cab3000f16b4003c001000f0034003c7a1000f172c003c11f000f1d24003c61d000f006c003c0f1000f1064003c007005f14f4017c275005f0734221401b823e006e3d0801b8e22006e417853c80332acc00ccac300331cc400cca2d003314a400cc2df003304f400cc2470fcd005e00480178852005e56180179566005e2d680178002005e00680178856005e21680178f42005e1b1801786aa005e00980178036005e0f58017823e005e02080179576005e56280178552005e3f38017802a005e12380178022005e16f8017945a005e1fc801789c6005e4c780178fca005e3ea801785821afa008c0010023000c008c5e9002316dc36940099596002655d8009802e002600880099566002600480198002006655b80198056006600c802f959a00be006802f8f4200be289802f8f1a00be057802f89a200be25a802f957200be025802f8e4e00be3ad802f8cee00be33c802f956200be3638168803316f41624009956600260088009802e00260008009801600260068009956e00261b1800986c200265618009805e002655980098f42002608c8009829a0026562800984ba00264d38009806a00261fc8009959a002600c800980122ae2017cab3005f047c017c25d0c39005e55d80178002005e00880178cce005e5598017801a005e3d08017802e00be3ad802f8e4e00be55c802f805e00ce2898033899e00ce5668033858a16f2017c001005f199c017cab3005f0034017c7a1005f1d6c017c72f005f1cc4017c265005f0d8c017c361005f004c017c29f005f006c017cac3005f07ac017c1d9005f1b6c017cac5005f269c017c2cd005f0054017c3f9005f1384017c2df005f1684017c247005f29a4017c0730fcd005e00080179566005e0068017823e005e009802a802300bc008c011002f2aec00bca97002f2b3400bc265002f000400bcab3002f003400bc00b002f005c019cab700670464019c14d00672b14019c16f00670fdc019c00900672ae4019c72700671e9c019c03700671e84019c72700671d6c019cab700670464019c16700670114019c01900670fe4019c289006705c4019c98f006719942454009899e00262458008802f2a5c00bcacd002f099400bc001002f2acc00bc00d002f1e8400bc01700671c9c019c75b006704bc019c66f006719c4019cab1006701bc019c1b1006700cc01cc03900772b1401dc461026900e60008039956600e600680398f4200e639380398eb600e633880398f4e00e601c803b8a2600ee268803b84ea00ee2bd803b931e00ee1fc803b803a00ee47a8a688073000401ccab30073003401cc7a100731d6c01cc66f00732ac401cc06f0073026401cc2650073004c01cc29f0073006401cc1eb00730f5c06c4017952e005e566801784ca005e00080179566005e00680178f42005e55c8017899e005e28980178a12005e05380178916005e1b080178026005e14f80178036005e0f6801783ea005e0f980179586005e0f580178faa005e10c801783b2005e56280178362005e151801789c2005e1548017802a005e1d880178ba6005e1d6801780a6005e3c480178446005e301801782f60a72008c02f00230994008c00100232acc008c00d0023002c008c7a10023004400bcab7002f046400bc14d002f0fdc00bcac5002f059c00bc16f002f138c00bc045002f005c01ccab900732aec01cc72700731e9c01cca2d0073006401bc78d006f144c01bc4b500d10066559801986c600661b08019827a00665618019802a09b200bc6e7002f122c3834011805e004600080119566004600680118f42004600880178eb6005e00b80198e4e2aea00bcabb002f00bc00bc001002f2acc00bc00d002f1e8400bc011002f1d6c00bc72f002f005c00ccacd00331eac00cc035003314e400cc0411589005e55c801784ca005e00080179566005e00680178016005e3d08017899e005e28980178a12005e1b1801786c2005e0098017853e005e0fa80179586005e0f5801783b2005e10c801789c2005e562801780321fca008c02f00232aec008c03700232ae4008c26500230004008c66f00232ac4008c09900231d0c008c7a100231e9c008c01700232b0c00840178cde005e55880178ce2005e3a1801786c2005e1e6801784ea144a008cab900231e9c008c001002319bc008cab1002301bc008c671002304bc008cab300230034008c7a1002316b4008c011002f187400bc7f9002f137c00bc8bb002f005c5624011800200463d08011957200463d380118a72004608b801189c200461518011958a00463f98011802200e60ca8039802a024a01bcabb006f099401bc12f006f000401bc66f006f2ac401bc06f006f06c401bc671006f1d0c01bc7a1006f00cc01bcacd006f1eac01bc035006f14e401bc375158900ce0378033813200ce1328033800200ce5598033801a00ce3d08033906200ce2678033891600ce2898033876200ce009803383d600ce08b80338b1600ce1518033958a00ce1d680338b6e00ce05a8033806a0202017c001005f2acc017c00d005f172c017c11f005f00bc018cab700630464018c367006301240b3402f800200be559802f801a00be009878c805b)) (q (ReplayFast.packedGroup 6 0xd60b48035827600d62cf80358a8200d612c8035895200d6024803582ee0162017c003005f0004017cab3005f0034017c4b3005f0054017c261005f140c017c017005f0e0c017c013005f117c12c40218046008600080218f420086010802f8f6614e2011c01d0047005c011c0030047002c011cab300470004011c01500470984011c45d00472b14011c7a10047001c011c00d004712cc011c38300472b34011c02f00471d6c011c357004700cc011c01f00472b0c011c3610047008c2864033813200ce0908202805f2b34017c003005f002c017cab3005f0004017c015005f0984017c45d005f2b14017c00d005f12cc017c02f0067007c016cac3005b0d84016c02d0a1500be566802f800200be559802f802a00be130802f824e00be55c802f8f4200be010802f83d600be078802f89722aea010c00300432924010c0010043005c010c01500432acc010c261004312cc010c383004303ac010c00900430d94010c5d30055007600b801d802a0076000801d8f420076001801d95660076259801d8706007655b801d8e32007642d801d803a008612c8021907e0e2a00ec001003b2acc00ec00d003b000c00ec00b003b005400ec261003b117400ecac5003b0e0c00ecab7003b216c00ec1b7003b2b0c00ec01f003b005c00ec1a5003b02642704019956600662a0801984b2006600980e8802f09bc00140158016005600180158002005655980158966005613780158706005622f801584b200562a08015904e00565618015802a005e55b801780c6005e00c8ab0802b209c00acac3002b000400acab3002b003400ac5ad002b004c00ac1d9002b06ac00ac1a7002b05fc00ac05f002b0bdc3c640078006001e2598007802e001e00580078006001e1c180079566001e00080078cce001e55b80078856001e010800788ba001e5628007803a001e00680078cee001e55880078cf2001e0038015825e00563d0801580660056226801588ae00560c48015957200563d980158a7200560db80159586005600a802e80672acc019cab700670964019c16700670124019c3630a050076001801d89660076566801d80020076010801d8016007600b801d8cce007655b801d8856007633b801d95620076001801d870600763d0801d80520076226801d88ae00760c4801d9572007600e803383d600ce078803389722aea00ec001003b005c00ec667003b000c00ec00b003b0e0c00ec021003b2acc00ec029003b113400ec457003900be55c802f8f4200be55d802f826e00be393802f8f4e00be3ef816e803b000400ec00b003b000c00ec383003b005c00ec667003b2adc00ec42b003b117400ecac5003b001c00ec1b7003b2b0c00ec015003b19dc00ecab1003b062400ecab9003b2aec00ec137003b1c9c00ec7a7003b00742844029956e00a621580298a8200a625480298a861422010c26f0005006e257882c802f000c00bc00b002f117c00bc26f002f0e0c00bc001002f005c00dcab70037099c00dc06300372b0c00dcab1003712cc00ccab30033096400cc15700330d8c11740178006005e22f801784de005e33d800080232adc008c42b00232acc008c45f002312cc008c2590061002606a800995ca0082003c7570001000e00480038006001e55b800788562b2a001cacb0007000c003c001000f0024003c2611565000e56580038016000e00480038852000e56180038002000e5598003801a000e2d6800383b2000e13280038006001e4128ac480070024001c00100072acc001cabb00070994001c017000710a4001cac3000716b4001c00d00070764001c41d000710b4001c7a100070aa4001c003000f001c008c03d002304f4008c1eb00231f94008c7d500230f8c008c4f500231d0c008c66f002306c4008cab100230ec4008c6d900230264008c78f002328b4008c62d01b1001e54b8007959a001e00080078852001e56180078552001e55980079576001e13280078b5a001e006800783b2001e20e80078856001e21680078f42001e0038011802a004600880198c3a006600c801b8eb6006e360801b86ae006e393801b9572006e267801b82aa006e283801b843a006e25b80528033000400cc42900332b0c00cc01500332b3400ccabb0033107400cc40f00331e8400cc001003319bc00ccab1003304bc00cc265003316b400cc00d0033076400cc67b00331a4400cc3ab00330fec00cc3f9003309b400cc529003317dc1114011883a004621580118852004621680118c2e00463f280118faa00463f3801187c6004635f80118cb2004627a8011857600463a18011836200460f482e2800f2acc003c429000f2b0c003c41d000f1e84003c757000f047c003c749000f28ec003c3e3000f1874003c7d1000f1b64003c647000f06c4003c529000f07c4003c3d70545000e00480039576000e00b8003883a000e20780038852000e2168003800e000e00480038852000e56180039566000e2d680038002000e00680038f42000e01e8003827a000e0f58003823e000e2718003806a000e3018003945a000e56680038a52000e0018011802200661c68019899a00661c98028800f0004003cac3000f0aa4003c265000f2acc003c5ad000f0034003c1d9000f1e84003c0070033005400cc4e3003300d400cc019003728b400dcacd00371d6c00dc26d0037) (q (ReplayFast.packedGroup 6 0x2adc001c42b0007000c002c005000f0f241f34001801600060048001800e0006001800180020036559800d801a004a004c00f0013000c004cab300130024008c4b31039003e559800f8006003e005800f8002003e006800f8c82003e0078011958600462148011800e00463d080118e5a00465628011816600461fd88268013002c004c00300130004004cab300130034004c6410013003c004cac300130024008c45f104d00260018009956600263208009800200261d18009956200260068009801600260078009958600260038009955600263d0800988ea0026533800987f6209a003cab3000f000c003c0070013172c40e4007800e002655b80098006002655980098c8200260008009801a002600580098856005a002cacb000b0014004c0090023000c008cab300231904008c00100230034008c00b00230984008c011002b005400cc4b306cd005655b80159566005630e801580920056381801584ba005600a8019863a2b0a00bcab7002f012400bc5cb002f009c00bc02b002f0f1400a4011956600460008011801200460028011800600463208011955600463d0801185f20046137883e800b2b2c002c011000b2adc002c009000b000c002cab3000b1904002c001000b0034002caab000b002c002c7a1000b0984002c005002f105400bcac5002f005c00cc2ef0033230400ccac30033006400dc31500372ac400dc5d1003719dc00dc2e5003700943ad40178006005e55580178002005e3d08017882a005e56280179566005e005801784c2005e55b80178c82005e00680178c3a005e02480178e06005e00a8017862a005a00ccac30033010c00cc2b704d100160048005800200160018005801600165598005801a001632080058022001613080058b96001655b80059566001600280198a06006602480198e0600661e28014802f0974561401589420056251801582120172008cab30023000c008caab00230024008c2f900231904008c00100231e84008c25b107d002600580098012004622f801184de00460088015956e005603180159562005600180159566005632080158002005656580158856005608c8015802a005e00d8550802b209c0824011801200460018011956600463208011800200460068011801e004656180118016004622f8011904e2b2a004c0110013002400ac003002b2acc00ac001002b003400ac00b002b2b2c009cab7002710ac009c7a100272acc009c11900271904009c16500272b14009c0b300270fec009c82700272b0c009c8c1002701240b34011801200460018011956600463208011800200460068011801e00465618011800600460008011801600463d080119596004621480118e5a00465628011816600461fd8826801f2acc007c8c10ae900260008009959600262e580098006002655980098c8200260068009800e002655b8009885600c2003c001000f2acc003c00d000f000c003c641000f172c003c005000f1874003cacb000f16b4003cac3000f10a4003c3610a050016565800585de001646080059032140a001cacb0007000c002c4b3000b0044002c00b000b0004002cab3000b0984002c007000b2a5c002cacd000b00b4002c013000b2adc002c003000b002c002c011000b0004002cab3000b0984002c45d000b2b14002c00d000b0054002c007000b2944002c7a1000b007c002c2c9000b000c002c00b000b0044002c001000b2acc002c261000b1174002cac5000b001c002ca51000b2954002c2ab000b0034002c009000b07ac002c03d000b0e0c002ca97000b2b34002c015000b004c002c029000b115c002c44d000b007c002c189000b2ae4002c26d000b0014007c12f001f19dc007c5ab001f2adc007c0ef001f03b4007c1eb001f1bbc007c001001f2acc007c00d001f0d8c007c355001f0f0c007c3a5001f0124007c6cb001f128c007c16d001f120c00740138012004e0f580138022004e00080139566004e1308013801a004e0018013802616aa004c0030013002c004c01100130004004cab300130984004c45d00132b14004c00d00130054004c00700132a5c004cacd00132904004c383001306dc004c0eb00132b0c004c01f0013005c004c02900131134004c45700130624004cab90013002400cc3650033174c3c640179566005e130801788be0062008c003002312cc008c011002f2acc00bc003002f002c00bc45f002f005400bc007002f2a5c00bcacd002f0e0c00bc541002f143c00bc001002f003400bc827002f2b0c00bc5ad002f214c3bc4011800200465598011801a004600a8011800600461c18010802b09bc00140079566001e00580078002001e00a800784c2001e3d08007800e005e0018017801a005e25980178706005e22e8017958a005e00b801d803a00860118021804200be3ad802f86ae00be019802f803e00be561802f86c200be18e802f880600be0db802f904e00be1f6802f8a1a00be0f5802f90b600be268802f8ed200be0a38ab88043000c010c00b00432acc010c00100430054010c26100431174010cac500430034010c4b300430084017c01f005f2b0c017c3610a0500860008021803a008600b8021956600860058021802a00861308021800600860068021896600861c18021804200be55c802f8a0600be21f802f86c600be26a802f805e) (ReplayFast.packedGroup 1 0x2ad4000c00100072af4001c25f000703c4001c2a700032b2c000c0010007002c001c0090007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000010000001000000100020002000000000521200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000010000001000000100020002000000000521200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000010000001000000100020002000000000521200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 48, 53, 56, 58, 97, 113, 128, 156, 184, 248, 253] 0x2100000000000000010000001000000100020002000000000521200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
