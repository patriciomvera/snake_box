import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed4072c3af01cb0ecc072c3ad01cb0ec4072c02b01cb03941dcc20d077332b41dccc3d0773331c1dccc53077333841dccc670773330c1dccc79077332a41dccc89193100f601e83b98762326a01ec03d07730eb4645403d876600f601e8c7a87670ebc1d9c3b318d50ebe1d783b9876a31521d7c3ab075f0ebc62143ab87520eae1d58c268753307c1d4c377184108361068cce804f009c1d4c3b107530eb41d4c03d07530ecc1d4c3b507530ebc1d4cce3075333941d4cccf075300ac1d4ccc7075303941d4ccad0753326c1d4cc8b075331ec1d4cc6b075331541d4cc41041b30cc106cb691869039666780e5993e03965be8ca08057333c015ccb500572e0c65b4027804e00ae1d9802b807a00ae1d8802b875a00ae1da802b875600ae665802b999a00ae65a802b996e00ae106802b98aa00ae635802b98f600ae645802b993600ae656802b995e00ae64f802b993200ae644802b98f200ae633802b98a600ae01580e5984e039661e80e581ca30ca015cc1f005700ac610420d875e08361d5820d98820836621820d986a0836613820d841a3082013c3a9004f0ec4013c3ad004f00f4013c3b3004f0ed4013c3af004f0eac013c3a7004f32c4013ccb3004f327c013cc9b004f322c013cc7b004f31a4013cc6b004f3174013cc55004f3104013cc43004f30cc013cc29004f009c1dccc0b18210ece1da83b38766315a1dacc4b076b0de462643a987620ea61d48c9c8763323c1d8c00319210ea61d683a9875232321d6cc7f075b0dec64043a9807a0ea61d48c7c807b0ee401ec3b3007b31b401ecc6f007b317401ecc57007b312c01ec03d18990ea61d483ad877231c21d4c3ad07530ea462d43ad87620eb61d68c4887630ed41d8c3b118610ed61dd83b5876a30721ddd0430777410460443b987520ee61d98c5887530eb41d4c3a9188d0eb61d883ad875a30ba1d8c3b507630ec460d43b5a0820ed681f8c0687670ea41d9c3af18890ea61d683a9875230b21d6c3b1075b0eb460c43b1a07e0ec681e8c04875f0ea41d7c3ab18550ea61d683a98752305a1d6d03d075b40ec60143ab87520eae1d38c14875340ec1d4d03918010e9e81c83a7a06e2ffa1d1c3a31fe50e967f883a3968a3fb2005c00b1d410e860058e9e873f002c74e439d80163a6a1cdc00b1d310e5674b800b96763a52004c00900172ef4005438d80120e365dd800a800f0024003cbb9001500160028007976a001a1c3c005070f2ecc0034383800a0e0e5d88006870300241c0cb910015000e002800396f2001a000c00100072dd4001437f80020dfe5b9800286fb00041becb7100050dee000837b96de000a1bcc00106f32dac001437780020dde5b2800286eb2d1c1bacb3d16ad0dc65a2837196762d521b1cb3d06c72d1c5a9436196760d865a28b5086bf281c005435d940a002a1adca0100150d664ff800a86af278c0054355939a002a1a1c9cb00150d0600583419386002219fc00b067f2704004433d80160cf64df80088677002c19dc9bb00110cce4b480068663259c003432f92ca001a196c963000d0c9e4b08006863f24d400343199266001a189c931000d0c46495800685fb249c00342db9246001a16cc91f000d0b5e00382d7923a0012168c00705a3246c00242a5800e0a9648c80048547001c151c91700090a8600382a1922a001214ec007053b244c002429991ea000a14ac8eb00050a463cf8002851f1c4400542798e1e002a13bc703001509ce36e800284df1974003426b8cb6001a133c659000d090e00182438c8a000211fc62d000508ee31480028473189c00142378c46000a118c603000508be3008002841b17fc001420b89ae00220fec4d5001107ee269800883f3134400441f7899e00220fac4cd001107ce264800883e3131c00441ef894a00220ecc49f0011075624d800883a7125400441cd892600220e3c48d0011070624580088377121c00441b9890a00220d8c4830011064e00481938902002a0c7c009031f11fc00541878012061e23e800a82f700240bdc47b001505e6004817988f2002a0bbc403000905d61ff800482e70ff4002417187f600120b7c3f9000905b61fa800482d70fcc002416987e200120a8c3c70009052e1e2800482930f0c0024147878200120a2c3bf0009050e1de800482730ee40024137876a0012099c3b3000904c61d8800482570ebc0024121875a001208ec3ab000904661d3800482130014084c3a5000d03e600280f98746001a06ec00501bb0e8400340c7800a031e1cf80068173001405cc39d000d02d600280b58736001a058c37f000102ae1bd8000814f0ddc00040a583f60002051c1f9000102860f98000813f07c4000409d82f2002204dc177001102660ba8008812f05cc004409382e20022048c16d0011023e0b58008811b05a4004408b82920002044c1470001021e0a1800080f3029c0024077814a001203ac0a1000901ce04f800480e30274002406f81360012036c097000901ae049800080d30244000405b8002016e046800280970004025c08b0005012600080498112000a023c001008f021c001404580f20002021c077000101060398000807f01c4000403d80de000201dc06d000100be0348000805b012c000402b80920002014c047000100960218000804701040004021807e000200fc03d0001) (ReplayFast.packedGroup 6 0x1bc418545d1841217463d583068b9f2cbc2e7c6390b9f22042f945cb857216fe16a830a83130e24293417f82fe06260c485468b7b2ccc2deca0d0b7b1dc43ca43ed87da2cfa2dbcb2f0b6f2d8401ac035165d16d659885b58de21b1a194cb4106532cfc194c883065116662cc8f508b6316647a745978b2e3eca2d6c5991ea516ae2cc8f548b4f165c7da45a59662168635186ca8b333d2c2ccc3871e99165e7d68597871a3eba2c5c2dd04f5131e3b884c68ad70b742b544d789ae3da22c3c4d71ecd15ce26b8f6a8ae3135c7b6443d9ef210f621e8f7a8adb3f542b6c5011fad15ae2aa827a8acf149c2b3c52b0acf06c42a3425184a22cd22b0cb310ac31b1c2b0c6cb0ac30bf42b0c26706c5157637a855d8dd6041a2adc00709211536598854d8d4e1b2a2a3c4f50a8f13b41b84545906e2cda298c66f0a6319f41b145258706149629a83b68a3f2ccc28fc7930a3f1e6c28fc35b098d147659a851d8a6e094228bcb4b0a2f176428bc4cf0a2f13d41b8450d8d4a14360928b3689f72cc427dc6eb0d9513ce29784f3972a14aa1edc8ff13590f5e59983d78f260f5e3cd83d786b60f5e50e837487a30f6c1e8c3d106c10f361eb83cd879a0d8226cc37909b3004c03d44d79ec6135e0028f6489ab14fc269ca5d1669134616e830e899f1764267c1f70bb9133627383688997287c56b44c992ee0d8a263c76906e913160ec8370898718e4470405980b2130e30c8b2e8983086c260c46d09830524260c16906c112fe51084bf89d62d0225ec1f5097b07ec29644bb82be12ee3768b30896711cc259cbad043512c629684b1975e14a2254c73d06e912963b584a58eea0dd2251c30909472e7c183439992160e661cc8b42894315845a5449f884a127e4d6849f91fe2d0224ec0b704a1126e20e849b8832126e59884998c7e2d0224bc721092f1c5c1ba44958b0e2d2a249c5df1695123e1c68370891b095459a448b8bba2d2a244cb390913080c1864487a06a41121e0c3c11e4912161e08f2289070f04790448187823c7a23fc3c11e390efe1df8dd888fb0efc6eb447b877e375223cc3bf1ba511be1df8dd088d70efc6e74027804e3592093c1271a9d11a60938d4c88cb049c6a54463824e3522230c1271a8d0df61be8d2688bf0df4692445986fa348a228c37d1a4110fe1be8d1e807b00f468a4439807a344a1d7c3af19ed10be1d78cf487570eac660442b875632fa060c0c1194910a60608ca287630ec464a44278762324a1d6c3ad1909106e1d68c82825b04b463a41298252318a20bc12918c10ed61da8c50882b0ed462743a987523092202c3a918450e9e1d38c1288070e9c6084401a06e2ff21ffcb47156d0ff65a38a5e87f72d142cc43f9968a1512194cb3b0651089e5a2822684b3096459a403980722cba1fbc7b907ef1efc14043f58e660fd639d837487e72ce41f9c2bf06150fc606b83f1816e0fc61e9810487ab286c1eac4b9079f1d841e3c739078f1d141ba4339862a0ce21e2c4f3078b13ec1b843c3966a0f0e05b825487833c641e0c0011e350efe6e583bf86fe373210dc46f168503966f580e5843637b201ec3af007b33ec01ec03d01c90ef61c18362875f0eac1d7c3af077900f61d7803d807a33221d5c0c107570eac65343af87560ebe1d78caa8183327c060cca1017702ec060cb31018319ec060c0c1165d0ef666283bd99b60ef666e83bd805632fa1d5c3ab077b0ec464b43ab87560ef61d68c86875704b41d5c3ab18ed04b6094812d825a3192094cc5d0253317c042c08502532cc4094c641166502160428129965e04a631e8b32804f049c013c0271aa1049e6a1812787023512013c027024f00f4093c3af024f34fc093cd2b024f0eec093c1270253337c094ccc702533324094ccb5025332a4094c0e3193d049e1be8127804e049e09681278756049e1d68127875e049e1d881279a7e049e1dd81279a82049e69381278766049e689812799f2049e094812798ca049e63b8127824e0ef664383bd992e32aa1ddcd2d077734ac1ddcb89199d0ece69683b39a560ece68083b3971e340a093c12d024f0eac093c3ad024f0ec4093cd2d024f34ac093ccf9024f33ec093cce7024f33a4093ccdb024f3314093c129024f3194093cc77024f321c093cc97024f329c093cc9f024f3284093c12707671ae4598412999d204a667381299a5a04a6695812998ba04a662f812982520ece35d8b30804f0df4013c0271a510df668d837d86fa3472013c02707670ebc1d9c03d0767345c1d9cd19076734041d9cd0307670ecc1ddcca9077733241ddc0e5077733e41dccce707732e2c67440e581ca337a1d9cd03076734041d9cc9f07672e04650403d875e00f601e8cae875f0ebc1d9c3b119310ebe1d783b3875a32221d7c3ab075f0ecc63c4027825a009a1d5c12d07570ebc633412d825a0eae1da8c52825b0eac096c3a9025b0e9c096cc3d025b30fc096cc33025b30d4096cc25025b3044096cc0b025b2d7c6064027804e04b61d7812d876604b601e812d876204b61d6812d99fe04b6072812d99be04b667e812d99d204b6673812d98ce04b663c812d991204b664c812d995e04b6664812d995204b6655812d993e04b6650812d992e04b6643812d98ee04b6632812d98ba04b662f812d825a0ee635e8b3081cb00f4072c3ab01cb)) (q (ReplayFast.packedGroup 6 0x2d023e9c0bd0fa3015c07f47cf920e292a3e6c9f10f9b27b41ba47cb80b21f2e30b87cb815a2cba3e4c0cf0f93035c1b047c7870624a219ccb3f06730fa419cc3890673015c19c47c585ba2d2a3e0c1690f8305bc27447b996921ee65a587b98aaa1ee624987b98a2215f23d9c2dd16951ec65a487a58aaa15ea3d1c80d16691e865918ad68f3f1ee4312437d86fa30ea3cec37d18711b6e36d8dde8f271b6c6f047898db6378a3c2ce371c751e0671b8e3c8ef738dc71c47779cbe398a3bace5f1cc91dae72f8e608db31b6473947678db239d23aac6d91ce11b5e36b8f448ea71b5c7a1474f9ede3dca3a5cf6f1ee11b5636a8fa88da71b4c7de46d18da23f1a35fc6bf1ff51ae635c90048d871b0c80d47438db6379239fc6db1bcd1cee71b8e3e8e7338dc72047359c6e390a399ce5f1ccd1cae72f8e688e4f397c73547198db239da389c6d91cf11c4636b8f468e1f1b5c7a4470d9ede3dd2385cf6f1eed1c2636a8faa8e0f1b4c7df47058da23f22381c6db1bd11c0636c8e7a8dff1b0c80e403d807a358237ec6bf1ff91bee35c9006804f009c6be46f98eee1be63b683748deb05f437ac18506e114161c584768a070544281c14302090abe28182af8a0a0dc2136cb3704db035c136c26d055f0434157457b8af62d221f3c95307cf0f9c5a146ed966a1bb61e186ed816e1bb612f81048dcf15d45a446659662199604286658c761992372c0c306c11b865a186e193621b7e36386df8d961b7e19685308dbb0b4c186451d968614760b2846c88e32ccc238c71f08e318dc1d344398a3a10e6048848c88071a74201c6a306c50eee39183bb8e3a09421a5c47116850d161a2834b86962d3209ec16d027b05dc09e43b582d20ed60b9813c82bf057c1dac6f516610ea659883a996860ea62d283a9936a0ea636383a992ee14c21d3c79316650836599820d8ed21e62094c6f102531bd41834117822e0d82093c20d19ad009e013803d824e00f61d3803d875600f6060803d876200f61d6803d825a00f6094803d876a00f61be803d987200f6619803d807a0ea669d83a99a560ea621583a981d232d21d3c3a707530ebc1d4c03d075334ec1d4c3bb19ad0e9e01e83a79a7a0e9e22f83a79a760e9e1d98d0e841b08341d3c02b074f10ac66c420d841a0e9e1be83a798720e9e1da83a782520e9e09683a7875a0e9e1d883a781820e9e0158cba86fb0ea41bec3a706fb10041becbfb06fb2fe41bec40306fb302c1becb59181900f61be803d807a10e6217843999d210e6673843988721b7668086dd9716340a36dcb330db7377436dc7b11bb51b665a586d99cde1b661758e6c8daf3cfc36bc3831e811b567d186d5800e3e92369cfb90da712e47db46d19f821b460048fc28d874054361d0170d871b0c367caad166d1b0e80b86c38b2a405235fcff50d7f2d2435fc4d51fed1ae67ff86b98942400212ac20f04a908e62a38492846308e4118c231169d1ade01786b7804a2d32359cea30d67220c75240119d6e004675c80119152004644e8b4e801b00dc006c011001b00345a646ad81a61ab606a8b4c8ba31744356c7ab16711aae815902c8d5315542be469b856e1a6e59b869b8ee22cca2bbcb490aef0f942bb42b185622cda34ac07706c11a4e06483b68d1f359c347c73f1ad112e625c8b488d132d04344c8e50d132fb447145f38be62cba343c3b502511a0e5a4868387ca15ea33fcea30cff2234752467b841e0962334c14504fd199e4728b408ccb04d4332c0c5165d198e0e683708cc314fc330c53715b9197e48389ac89d32d04274c36d09d32d841b9449989ce1266274849989321e4a32ec5d50d99196e216865b88660d8212bc257166919660b28657815a195e1e6862b8c56195e06b810082272cd4089c0af09190436086811382260d82329cb370ca70ab4329c077056106760ce8653832e0dc2315c6230c5703fc315cb770c550da65a083698a160da62a3836983820da2328c5550aed193e59a864f841e095a172c2e50c9f210c59b40ad819e02b605681068c9b2ce4326c2dd0611192e59a864b81761fc2324c8990c9322842fa46479286191e4a6836289232c94248ca1515ad0cae203832b885a11d208fc11f065714341b0431196860c464d88311862226b20e2c32b038b141c2a5403b968200ee1b4803b80760dca0ccc199038b066c5a641bd837a07160e284908c8b088c140464386d22d02320c3e5169106b60d683708c7b0f741b04631969218c606b8631819e18c61b086318a6a18c61ee857a8c5b02b4315c0bf06c116562ca8b4a88e711cc5a1436b86d62d02314c3e5168504fe09f8b308c4f0464302462584fe18963df862584462cda311c1010c472d6c08246218af618865df85768c3315dc5a446138e3a2cca036c06f00db01b413f46119666183638e87928c170abc59b4607943e2cca302cb410c0b0c841b446039696180e16e86038aaa122a300c9450c0324ec1b145ff966217fe36685ff978a1b2a09ac135166117f62808b4a8bf70b745a545f9967217e6100830c8bef0f942fbc3e90bef0fbc2fbcb430bef2cfc2fbc907117d17d634b85f58d422d3a2f6c2d50619179e59885e78a62179e1b185e78d3a1b32254c7350951179631785e58c662d3a2efcb330bbf18fc2eeca1f0f25175e48385d79216149a2eac6f50bab) (q (ReplayFast.packedGroup 6 0x1b42231c5ab08c511462d584508b5b16ac2d645b18b5616c21d5c5ab0755167e2d58836885716ac215459d90be29a22a7c991131d141e4c886b4889b29143c142f185e2153a033c44d00cd07b628381ec836b141c0da42cd8b3e0b32114c59f0451166e55d8ab8875f16742cd42ef8b3a0bba093c127075d20e60938cf0906f049c41c442b885620da41ac42b106916b62d68cec8b6316c467640c1818233b241cc5ad19e520de2d88cf2906b030467943ab81820eaa37fc6ff204d1dde37f902487473f741d145978b2e3f4a3b3c7671fa515c62b887768eab1d543bb48338ae23e1a411c7551f0d0f0678083c08ea73c043a948219dfe1d4a40fcecf1dcd20767668ee68e773b3c774400b80163aca38cc73b1d6511ee38c847a8e271c4c23d47358e321cd240dc7130e6920667018e1a8f3b380470d47939c0638723c4ce011c390efe6d683be8dfb36bc1df46b99b5e1bf2013c0271b29117e0138d92885f10bc22f43af875e1ae23c2c42f0d7116b62d68cd28183030466945b1818216c23c0d0292059100660584008ef730342004599981616623b5cc0d0b31161e2c38fd08ae715cc3b547778ae63e2226bc5731f0511f626b847c8eeb135c7bf476b89ae3e1223ec47d1f0103060608cba824f030409345ad818216b237fd0110dfd1b0e80786c287473fa41d143a59fca0e922cbcf9b0b2d1d9e7cc85968ae33cd42b847559e6615c21e0cf1707811d4e78a83c0890b3c4c242474f9e221212241cf0f09051d2e786848289033c2c24047439e12120223fcf0708fd1cfe39f8ebe825b04b4755473f825a3a9a005ce9300151cee748800a87433a3c1d047399d1a0e821cfce89073d0e76743839c87371ce41cd43959d060e6a096c12d07291ce60968e8488f7397423d47359cb611ea23cce5908f11cce72b847888df3954237472b9ca611ba235ce5108d51c9e727846a88c31c9c230443f9c961182096c12d087d1c9e0968e4c8e3338d439a47139c661cd2388ce310e711c3e71787388e1b38b439d470b9c561cea384ce290f011c1e71387808e0b1c143c244299c461e12096c12d08511c16712812d825a3822381ce0d025b04b46f74701825a37ca1dfcdc7077d1bf66e483be884f371421346fb9b86109a20dcdc108351b6e6df841a882f36f420b46d99b76105a20ac6d9082910166db8414825b04b420246d99b7204b60968d9a8daf367c096c12d1b011b566c2812d825a35aa369cd6f025b04b46ab46d1825a356a234cd3908d11afe69b846888cb34d423244638d7e118a1d8cd3108c504b609683b08d7f04b4699445f9a22117a35ccd0f08bd116668684588d0f342c22c44518d0e11421d6cd0708a104b61d6812c8d0f34241d6c3ad19d50eae1d68cee824f0eac093442b8856049a1d6c3ad19a116c666a83ad875a32e22d6c3ad19790df61be86868b571e743434487a062121a2d3d033090d10065fc84008b332fec20043a387461bea1d2c3a50d710e8e1d186fc874b0e9435f45978b2e1c122c3c5870da1165e2cb87068b0f161c36945978b32169a2c3c5870b2d16667d087088b0f3e7c36a45718ae21c2a2b9c5730e19135e26b874e88fb11f43a545718b5615c22b9c5ad0ae5135e2cc84d688fb11f42c345ab8b563d822d6c5ad1ebd16662cc8f5c88fb11f47ad45ab8db616aa2d6c6d90b59166636b859888fb11f42d846db9e7a1c3a36ccf3b0e211b5e79c86d688fb3cdc3a943959d020e5223dc7270e0111e6395871288df1ccc38c446b8eea1d9a230c7770db110fe3aa843f9c921daa214ce210ef50efe1df8702884f11f439f441b88f61d0a20bc4790f1110562378792880b1b6c202cdb508d50ec66978460825b341421f40c1825a03021d6c3ad085104b609683b0875b1014213412d825a0eb2202c41b080b31cc202c417080b30dc20a4401880a10062008c0e8d9f165436743e387c6205e1f38b3e8dc30f74370c7c90dc30f4c370c3610dc3084c370c56904fd0f563708b3084db282c1ea426584ca09b21b4c51506d1127e20e849e898313045a1441989ce10623e5c61d0f951a4e1c186928ccb18fc33246dd856a1b72340c255166906f600381bc8c230824308432b86562d0a310c81116710a4605d868084630a4411843b5876a2cc209ec13d1661172e3108b488b6f172c59c44cf8b6e00e21bcc4cf169502a600180a880f70de403d44db8012136a159c2b3166d0ab61568b3685530aa459b45d98bb22d2a3d3c83b166d0dfe1bf87a68f331e6459947958f2a2cca3cbc7971665205643d8b38902720cc59b480f906a2cda1b7c36f168115d62ba8b488d9b1b34598403380662cba405c839166d1b263648b30900f26d45a1480593622d0a400c9b716851fe64d98b428e2b0e0438a47f1871a27923f7c8c1167d18261bb860887930e1c1e445db8bb62d2a155c2ab166d17862f08b4a8fdb231c59f437b800e274a129c253166902561bd809486130c2459c430d861a2ce22bcc579169115f62be8b48860f0c1c59c430b86162ce223ac47516851e6e3cd8b328d971b2c59846c78d8e2cc23f0c7f1166904ee09d8b3086db0db45a0446d88da2d0a1dbc383076d0dce1b98b408fbf26b45a14037806e2cba018c031165d19561bd86548fbb231459f47db917e2cfa3ecc8bd167d06e60dc8370883310642dc47d791c2) (ReplayFast.packedGroup 6 0x1d8e79787638e0e1d8e3a587639c1e1d8e77b87639bea1d8e76f87638db21d8e76287639b421d8e75c87639d6e1d8e4538854819b0d34066c421019b03341b044a59436129644684a5894a1d8e3b18b4e922312e4373490f9e52243e1cc8f26921b10d43634339967e0ce625a83389177104c45d490b9d72242e5d28eb6920b3a8c482c3251d4924065d6847291fb100c364485b80b2216e30b885b90b603fa47ccb3911ef0b7418548f585a60c2a479cdeb11e708546f6411b99d2046e08d8ce691e333a4478c6a519cd218639388619b422186430870691df35a4477c8b51acd23b66f588ed842a37b2430c8611c1d23ae7bc88eb9ef623a622388e9888a0d8246dc25111b715d446dc8d311b5036665a80d981b232da472cccf11cb1e0c472c8e51969239e77688e797563baa472cccf11cb1e0c472c0d9196d18ee59a863b83060942053cb41014f18ec05348e39d46238e4458ea488433bb4210ceeb08430d4c210c34716990186030842091c32f843f046d18da22cda46fcd6911bf0f1c6b348db8972234246cc72711b33cbc46cc39d11b31d2c46ccead11b33be446ccec11db5235e08688c691ab085440548d38e462cca468cbdb0ec1233e43e87d6919b123c37c48cb839a232e0fd8370828304d40a0cb8b0281232625c8760918f04fc463cb6d027523161b088c384321232460c3e9167d22fe30b88bf80b222fe59f842187d203fa02fcb3900bf055402fc05f0615103e207842188420d8202fc7c51671014602f805086a33bb41a8c3511dd522f63e481048d4f1f242c5455f8f92157e13f855f8abe0d8234fc6a70d3d22ee2038360917337e470940a79682029e47f80a68227084c08948b5878e22d600481ac90831184420cee110833bf4420c74f10831c24420cedd10833be4420469f823e1a7e34f88b5870e0d8a459ca1f1167288c459cb4111670e4427948af910e1f1a04ac061012b0f4407f405d871e017602e809480ff01fc457c08116990eee38f83bb90b60eea456c085074d1e8650a87a182ca1e863d08b4281b7036c1b048a189be0dc244bc8970d95226659888998176226605e88998d8e226631b8b2e912f1e344094895898e22563e1880a8c87047c1564431968210c604284318c6e10c6321843186da10c65978431864210c643d843091272ce4449c15507e522461c58b40911b282c446ca1b06e90d36776834d869a3baa336c88b0fb110d633684358cf20d8a218c88d06c10cd676383359dbe0cd677e83358e9e0cd6798833590660cd63b383359f2a0cd626b83359e5e0cd63a583359dee0cd677c83359dda0cd677583359db60cd61a683359d820cd61b083359d720cd619a8eb686d73de41b5cf7b06d710c41b5c43506c1029e44087d6808b0dac022c643008b0114053c0a71699223e1b0888f8f922236109827e91130854444c20f1025220e10a8883841e151243dc0d510f7034c43dc3450f910abe7eb82af855e3f5227bc4f710f713bc1b84875820a21d65b3810690cf1a9c433c69f06c501460288b4c90c31b646fa485f9d46217e18b8ea490bb174c295485b817a2cba3dac7b516651df61fb877d8c8a2cda3bcc77d0ef31de41ba48599662216631b88598ce21b1a42bcb4b10af0bac2ec48559b32215637c8d96878b03dc12842239bd6088e1118dec833f3f5c0cfc3c51fa903866b480e1833e359a06fc0e101bf037c1b041ad834a06b2429c1d506e12126076827e8cab1e6432ac20d109118d631a8655920a195208acce9022b04546734851811a06b2421cb3310872834421c7710f2d1e1604b84c48e07129c381c4af06e1177631d85dc8da30dd4368c7bb08a31da4405437d87aa0df61be84518d0e114623284519aba114622886d1875a1b466c386d18dae1b4636c86d18f0a1b4635f86d19abe1b466ba86d19b1a1b4601e86d188be1b466bd86d19b1e1b4637e86d19b521b4637d86d190321b4636887039b4a1c0e36d87039bfe1c0e6fd87038e06210e70b88439c26210e70788438e6a210e38888438e1a210e38288438e32210e39988438e56210e3938843903a210e39c8843873e210e1ce88439d62210e75788439d5a210e76488439d8a210e76088439dc6210e76f88439db6210e3a988439dfa210e77c88428b8716ec2e1c5c304fd212e0118b4c90931dc41ba48479dda211e4658eea908b3b2c422cec7108b2084422cee3108b3b7c422cefb108b3bdc421c74f10831d2c420cf3110833cbc420c8331083135c420cf950ecd20fe2ac8618907b15642bd483b87d62d2241cc5d7072f0e5c59f447f88fe3caa41bced71de920d676b8eee8e133aa475e44619d523b0a1cac461072910fe21f83948da71b4c38447059c161c22214ce0b0851105620a8df0880b10146f84703882a37da380c4051bed118e2318d9c8dbb360c6ce46d79b06368a1d8cd591ad90eb66ac8d7287370eb41d8412d8e0a04b6096839b8736118623086d58e061b4e38086d18dae105620a86b58daa118e36983d588c61b42188c31107a9118e35a845188c611461d584508b571b7459c437d86fa20e2060c5ab01811e0e2d58834824f16ac093473f8b5620e2382c5ab0e7d04b62d5812c873716ac1cd44618b561182381c5ab0e091c062d587028daf16ac38044158b56105236ac5ab0dad1b4e2d586d48da316ac36946b58b56)))) (q (q (ReplayFast.packedGroup 6 0x249e309825880bf2d2402fc2bf00bf198402fc05f124f14ec493c53d124f2d24493c7fd124f21c4493c2fb124f1b3c493c935124f2cfc493cb4b124f1cdc493c9271273155449bc0cf04fd249e5a489279696249e49389378c0624de32d8272926b2d2449ac4b5126b0fa449ac619126b15545a5493383b62cda498c607168123065a488c1897223064f688c1918215d211cc239169524be36e84048b3f22d413d442b8856167e015859e925701c413f4925862a00c248bc4b5122f0e4c29348b78b921862458c7c30a4d22861c08374909b213459b484f9692213e281884f87a61862426c4c710151c6e50d871b8a3e1c6e38d888c90970afc425c30f0bf520e643a8839820e20e659f883980b220e648387d8862f0c5c59f449f893e2cfa419c55705011f0e5a187c390721f7a3d9c1810f670844129474196661d063ca874197ae1e5a391c7870e47131c391c76f0e471d94391c7610e471d045a744a58c6e129639483a682330464252cb39094b080c252c30d0f8904665a481198232129656b84a589aa12962528723861a1ee2252c7b3167110c629484318a5610c625388a084e72d0c139c80504e72fbc3fc4119922e046602f81199662046659c8119906604660b28119968604660b38119969204665998119924a04661868119925604665f781198ff2046608c8273966a09ce38e82738ff609ce5a582738c0609ce2aa827392ee09ce4b782738a6209ce3dc8273925209ce26a827381d609ce31287e082332ce408cc8330233059408cc05f02332cc408ccb430233059c08cc917023324ac08ccbef02331fe408cc909023323ec08ccb330233285408cc39902332d2408cc92502330c3408cc209023317e408cca1f02332d0408cca1b0233288c08cca0b0233058408cc14f0233226408ccb4b023309cc08cc085023318dc08cc78d02331e4408cc119086312a4218c7fb08631c8c218cb37086310c4252c4a50f871af43e1c5f50f8721343e1c37f0f8714043e1c5db0f8714bc3e1c92d0f8725dc3e1c4b90f8712343e1c4030f8723443e1c2150f8722dc3e1c80b0f872b243e34723965e1c8e5a5872396821c8e2a787238c121c8e1288723891a1c8e0c5872384321c8e2a3872389261c8e2ed87238a5e1c8e2a887238aa61c8e222872388921c8e25c87238ad21c8e1b8872386c21c8e468872386421c8e02c872386de1c8e01b872382061c8e1a7884a8c132d2c304c53b0bd3151c496454f842e0c7a218c63708632cbc218c08508632d2c218cb37086310c42a7c4a50a9f17942a7c84f0a9f26042a7c7a70a9f176c2a7c2150a9f12342a7c2590a9f14ec2a7c1810a8d129659784a58c1e12963b084a5897212963e684a58a5e12961c084a58f86129638a84a58a8e12962f484a5864612960c5803288632cdc218cb4b08632134218c37f08631e9c218c50108630854218c92d09190ef65a583bd8aaa0ef624983bd8f720ef629d83bd8e6e0ef62a3831f8302096208ccb4b0233180c08cc5550233111c08cc4450233124c08cc88f023310c408cc5110233046418fc53d0afd09ce5a5827380be09ce59c8273906609ce0b28273968609ce599827382ce09ce44c8273922e09ce495827397de09ce3fc8273921209ce47d8273943609ce5058273969209ce4928273861a09ce10482738d9609ce1338273865a09ce139831f877a0c7e254831f8e460c7e3c5831f8a9e0c7e18f84a592ee129618984a5863212962ed84a58a02129645884a58f9a12965e584a593da129614784a58c1212922a7c6cb0a9f08ec2a7c2730a9f0cb42a7c2670a9f2d2c2a7cb310a9f0d8c2a7c5610a9f0e0c2a7cadd0a9f20b42a7cb370a9f0ffc2a7cac10a9f141c2a7c54f125f1ac4497c98d125f111c08f47238ff61c8e3cd87238e4624be1dd892f84b224be29d8736925b124c496c5630a5d1cde5a587378aaa1cde1088238877b2d2c1dec603077b15541dec977077b0ef444743f594360fd650583f587ea1cde2f287378e6e24b63a0888c92572ce4495c8331257059c495c16512571f7c495cb4912570fbc495c92512570c34495cb4b12571554494c4931253144430c49279696249e3dc89278c06249e2aa89278a7a223a492cb390f8922c650588b1943622c625488b191a222c63cd88b18c1e22c645889258fe21292133c6c704cf099c36549239662248e31b89238bfe248e3638923865a10d2490cbd90fc12476363891d8d962476133891d865a180248bc05f122f2ce448bc833122f2d2448bcb33122f245c48ecad7123b135448e491f88e22cc248ecb3f123b0fa448ec4b50ae9246e598891b8c6e246e33b86c6923307c442949179662245e59f891787d2245e0b38917943e245e50a89179446245e5a08917896a245e19c89178712245e59789178a4e245e29789178e3e245e31b89178bfe245e104891785f2245e3cd89178d8e245e33b89178cf2245e59a89179696245e48b89198aaa15fa48bc53d122f14ec48bc661122f151c48bc82d122f2cdc48bc69f122f076c156491583f2245643d891586e22456108827e911f111c447c445111d12b625689138aa218620c4c4b503112436598890d8c722432419c8f916951d8e76587639dc61d8e77d87638e9e1d8e3a987639e621d8e4198763908a1d8e3b387639d5a1d8e7ca8763873a1d8e26b87638e4e) (ReplayFast.packedGroup 6 0x19b4192c325165d06861a881a1884206860d08370926312d449849c99b3227263b98d968b7f0ad42df49b99e6226e62b889b989ae26e2453c8a71d71268639589a0938f2cc44e3c6eb10b106f659781bd82fe06f602a81bd817a06f626781bd813206f62a381bd8a7606f24e2c099099d270e29e836093070d844c1c7c11307180c4c1c175130705b427442198432096218cc32d06330d8c18cc31913070c4c3f8446d869611b65a1846d88da260e1e6898286970d2c5a14895912a0dd24e0c1650c9926fe10d89bf8ba60c22453c8a71d6d26f627689bc93130ad44c4434b880e0d2e216834a88db2d0c236c36108db0f34236c41308d926f62a389bd833a26f6108828091fb2cc447ec43511f924160aa805e90bf241442fc85f165d26ee059836093733e543b349b193622d0a4dbc6f1061126d659a89b58e5226d633b87e0936716cc4d9c4d515b926c63ef89b18f7e26c60af8308935f0f9c30c47bf96861efe37887de844737ac111cded0447088c3dfc7bf166d26b66cc89ad9b2e078e3b981e383c62cda4d2cd2d134b057c69549a1873e268675786d4885f080c217499f9696267e16e87b8933b0dcc4cec4e9133b0db44cecb2f133b02144cec8ad133b222c4cec71b133b0d5c3f74999894e26662ab857c932312dc2ba498f9fc2263e2b683a291473ae4451c8a31d6d26360d68d6693170c344c5cb8d06112626169830e930f02141d34985943e2d021e5cb4307970f2c4c1c433043525fe5a4897f879625fe2a9861892fb2b644bec78b101525e63b7874092e7084c4b9c65b0a2d25b61b3896d8a6e2b5a4b5c0bb12d719cc24649698aaa2d2a4b3c63f166525965a489658aaa259649a89658afa259629d854692c713944b1c4af0a4d1fae3f5825892c30dc44b0c54712c3137c2954935842224d612c8935811a0a02472c52911cb149c472c4e50a8d238e25f8526898b024c26248d38b4a234e59888d3886a1b1a422c0570c5521065a18841885a11ca031c06311c91e0e4718783926a21023b1c8e30ec724d442246d5926a1b564718762866b24d419ac8e306690df6469837d926a0df6031837d91c60df22b9c9350ae511f649a847c825b234c096c06302591ad646986b580c61b521eac06307ab234c35a43bf91a60efe03183d4804f009c1df46fd804e1bf235cc0270d71030603180c08d7f018c3c145ad80c616b22d8c0630b610eae03183aa8857018c21543ad91a60eb2093c1270d7d1cfe031873e8eab24d43aa46d391a61b4e03186d28ae324d42b8459791c6165a1d8c8d307611d9e47187668b0f238c2c34823926a208a26bc93509ad1dd649a877488c7018c231c8d308c50e56031839591a60e5220ac063082b234c20a495f91a635724aec8d31abd00f601e8d7a92b700f46bc49578e3a2cd2443c8870805214e3fd8b3487d70fac40b453f966214fe086853f918e14fe5a0853f943e029a1edc3db16850d9e29f8b4883ef07dc42943659792216a006cb2f001b0e14006c365001b0d9c00646e7896a1b9a4aac81112ab20244aac57b12ab02dc4aac3c312ab09a408241d98aae07660ec828092a708243cc494f9662253e20186cc929b0afc4a6c0b70275252e5a1894b91fe201a4a3c20312870e2c217476f8ede250e3b28b4e928312e44a0ca49116124f62c185b88cdb2cfc336c6170cd913160fd84c492772cd449dc53704ad17d659b85f5901e17d65f1881286ff0dfc2fa4885910a0dea255c4f5095712ac29649398382151a43ec87d0f8d24de3a18937890211a6473883488bf023c1b8442f896e149a1dccaab15b50ece09383b388d20ece35f83b387661a1a013c03d004f117c013cd7f004f009c1dccd6707732e4c6b4412780c6049e09383b99a060ee668083b9877210ba473cf0311cf239c78249359eae24d649a8937967e24de7ac883a926b3d5c49ac3e71eb1238e7e688e3897e3f2a01ec03d11a7354c469c8d31aa9018e61a806380c6238e59f88e38c3e30ca031cc3500c7018c61940279af2009a217c73f085d217e42f88e391c62cfa498c3e90c3124561ee89158a7a1ec246ac8bf11ab1c7c3b048838c2e17ca022c0d5008b034c022c7c9008b04cc0224865975215f2425c213126d114648a845190f611460ec827a81bf32d406fc0df196d017e02f84508da3060412d431d9d460c7618e8ea486370c6c2adc18b0ab513ae0fc837087df12a41f74451902211463e283f287df22d4140405f9096017e15f805f9262017e02f83ef87de11463678451959a114608c845185f6114636787b887df2d241f7c3f107df0afc1f7c3ef08a31094228c40f08a32b74228c7e702250fbe42583ef84060fbe59983ef857e0fbe27583ef840e0fbe10083ef84120fbe50583ef94360fbe50f83ef88a20fbe44683ef91820fbe5a483ef87760fbe05b83ef8bf60fbe44983ef90ca0fbe3fe83ef90120fbe24683ef91060fbe0a083ef81060fbe59783ef917e0fbe3b083ef8e8a0fbe1ab83ef96960fbe3d883ef8aaa0fbe2b583ef87de1b461f486d187ba1b462be86d190f61b463f786d1967e1b4629086d191160dca228cb3308a30afc228c0b708a31b44228c89308a32194228c80908a31234228c21508a3083c228c451166d1b461a086d185be1b4616986d1966e1b4636888d58ed2235646a848c80bf212c02f492791a6)) (q (ReplayFast.packedGroup 6 0xc340d9c30903673e2c0d9c493036717640d9cb310367057c0d9c14f036706cc114c0d5045303a4114c1b5045308a4115c28104571df4115c28d04571f84115c89704572cdc0d7c66f035f1af40d7c6a3035d08a648d822990be08a60d08229836e08a659b82298b2208a61b88227811a27120dbc223036f256c0dbc6bf036f0ecc0dbc95d036f35d40dbcd91036f362c0dbcdab036f34040dbc687036f11940dbc95f036f35c40dbcd87036f369c0dbc427036f37f40dbce17036f1ae40dbc79d036f1c3c0dbc47b036f1c640dbc733036f1ce40dbceb1036f207c0dbcb31036f27240dbc8f1036f36840dbc0c1036f106c0dbc39b036f37e40dbc3b1036f384c0dbc6dd036f1c2c0dbc417036f1cac0dbcdf5036f0e7c0dbce0f036f3abc0dbc707036f1c9c0dbc39d036f3ab40dbc763036f3dec0dbc977036f25bc2f341b59c8e06d614d8e448367287c0d9cb4103672d240d9cb35036720340d9c3dd036705e40d9c7fb03672d2c0d9c2dd03672b3c0d9c8730367020c0d9c18f036714840d9c3090367057c0d9c98b03672cc40d9c5550367143c0d9c5d90367124c0d9c30d03670e2c0d9c39103671ec40d9c137036712d40d9cb3f036712dc0d9cbd90367040c0d9c56b036718940d9c27f036701640d9c7e103670a340d9c26d036719bc0d9cb3703671e3c0d9c5a5035f18041d4418f966a063e5a4818f901a063e1ee818f942a063e50f818f9446063e5a0818f82f2063e5a5818f8f62063e099818f826e063e095818f85ba063e439818f8076063e0c781af8a5606be4c581af861206be27e81af89fe06be0b081af82be06be0a781af8d5a06be48d81af969a06be08181af809a2cba0c7ca23031f287c0c7cb35031f1fec0c7cb49031f20340c7c3dd031f2d2c0c7c7b1031f04ac0c7c133031f00ec0c7c373031f04dc0c7c2dd031f15540c7c083031f12dc0c7cbd9031f08240c7c201031f081c0c7c511031f17640c7c0ab031f1ab40c7c103031f15ac0c7c05904d905e65a18179871605e6209851c81072d24041c08302f30f740bcc61902f315545a54083942a020e50f80839446020e5a48083966a020e3fd808390e6020e5a08083831e020e30c80838afa020e1f280839686020e5a5808385ba020e0bc80838a4e020e29680839316020e1848083870a020e1c7808389fe020e0af8083829e020e075808381ea020e07d80839236020e2b5808384fe020e04b80838106151a0bccb3502f31fec0bcc80d02f32d240bcca1502f3287c0bcca0b02f3286c0bcca2302f32b3c0bccb4102f32f640bccad302f32b140bcc179035f063c0d7c619035f2d2c0d7c2dd035f24c40d7cb3f035f0f4c0d7c3eb035f15f40d7c209035f08040d7c207035f080c0d7c195035f039c0d7c0eb035f03bc0d7c7c9035f21ec0d7c939035f27540d7c381035f061c0d7c88d013b02740d7c281035f0fbc0d7c08d035f02640d7c8d5099d027659f809d96820276048809d813a06be10f81af899e06be59b81af917e06be46a81af933a06be1ab81af87221f6a0cac203032b08240cacb4b032b0b740cacb35032b15ac0cac625032b09fc0cac3c7032b1f840cac097032b1d840cac0bb032b187c0cac6170049063e2aa8b4a82f32cd40bcc7fb02f320340bccbd902f321cc0bcc75f02f31d6c0bcc75702f31d340bcc179031f18640c7c555169505e659a8179968205e61f4817987ca05e61ee817987a605e659f8179968605e63e6817993da05e61c08179969605e62aa817985ba05e62be817984f205e63f08179817605e6033817982c205e60aa817982be05e60a7817981d605e607d8179923605e62b5817984fe05e601281798a4e05e62968179870a05e62a3817989fe020e0e380838382020e26780838d6e00c2012cb2f004b2d04012c201004b0644012c4cf004b01e4012c02501070654041c22b010708b4041c1b501070bc4041c1af010705e41fc40678fc2019e05d80679696019e16e80678aaa019e5a080678612019e18580678402019e10380679272019e08380678ad6019e13f8067803e019e0c88067831e019e0bc8065835e01960d98065836e01961148065859a0196033806580ca020e0ca80838382020a0cacb4b032b0b740cac555032b0d840cac227032b164c0cac603032b124c0cac5150f81020e05d808380f2020e1108083966e020e16380838a3e020e04181958be200ca0c7c517031f08e40c7c3f9031f05c40c7c28d031f152c0c7c549031f06d40c7c3af031f06bc0c7c18f07f506460e38191832206561fc819585e2065249cc2071273080449ccb4b12730b7449cc55512732d0449cc7c9127321ec49cc9d5127324e44ecc51513b3124c4ebc1710bb124e6297893992720dca4eac16d13ab05a43014279969609e616e8279870209e65a0827984f227563dd89d58c4a275659b89d581d627563e489d5861227562c989d58402275610389d58926275611c89d58f36275643d89d58a2a27560e089d5810a0dba2adc20906110c8e191855a93a7005c05449d190f227460b3830a939f12bc4e7c53b0af9273610889cd969627362aa89cd8e6e27360b8851693972cfc4e5c4b71397080c4e5c15f139705544e5c9cb139b1f6c4e6c807139b19b44e6c89f139b248c4e6c1bd139b2cbc4e6c05503a1272e25b89cb8aaa26ba336c7d90cdb) (q (ReplayFast.packedGroup 6 0xb1e06882c781820b1e1cd82c787620b1e36e82c7880a0b1e00c82c78e0a0b1e35a82c788de0b1e23582c7873e0b1e1ce82c79d5e0b1e75682c79d960b1e76382c79dc60b1e76f82c79df60b1e77b82c78e9e0b1e3a582c79e620b1e79782c78ae20b1e3b382c79f2a0b1e2b982c79e5a0b1e3a182c79de60b1e76d82c788c20b1e21f82c79c8a0b1e2c883bc80332cbc00cc77b003300643b540d1996a03460688cb684f32d2413ccb4b04f309e4163c4b9058f155430c4279944609e650f8279969209e6041827990e609e61148279912609e65988279941609e650d8279861a09e61048279858e09e63cd82798c6e09e65978279891209e64e88279969609e644c82798bf209e6116827984f215265e485498c3e15260818549840e15262a48b40858f08a4163c873058f2d24163ca1f058f282c163ca1b058f288c163c083058f224c163c9d1058f2264163c30d058f081c163c209058f17e4163c489058f2cc4163cb4b058f08b4163cb41058f1e34163c2c70a971b1c2a5c2790a971a342a5c61f0a97185c2a5c1030a972cbc2a4c5550a9324542a4c7c90a9321ec2a4c6190a9327541fdc52109d10ebe232895e8753154c1d4c149075318641d4c5110bb10bc62538912859b12bc166c53b06450b1e25c82c792220b1e3e682c78c320b1e29d82c78a7a0b1e1c082c78ed20b1e3b682c78aa20b1e2a982c786e20b1e59b82c78b22190a13cc8d104f31d8413cc3c704f3155413cc91504f315ac13cc28104f3172c13cc9cd0f9108b65a5822d969208b659f822d8aaa24c2114c2dd169506d60aa81b582ce1b2a0d9c895166d06be45b852e831f2cc40c7c105031f188c0c7c0bb031f02bc0c7cb2f031f0d840c7c71f031f18dc0c7c387031f17cc0c7c8870d91020e041818f85ba2d2a041cb490107020c0c7c5551695020e0c780839692020e04181af894e06be25781af966a06be3fd81af90e606be50f81af944606be0d781b3966e06ce0da81b3856e06ce11481b3836608b6184822d82ce08b648d822d965e08b6249822d847208b6301822d8a1e08b610f822d8f8208ae3e4827e84530a34114c27f04531f24114c593169506d618681b58a2206d65a581b5892606d62c981b58b2206d63e481b5836a0dc20d7c18f035f28540d7cb49035f020c0d7c4b5035f2cfc0d7c90f035f3b440d7c4b7035f35fc0d7c4a7035f12bc0d7cb35035f1fec0d7c80d035f03640d7ce1f035f333c0d7cbd9035f38140d7d00b035f21cc0d7ce7f035f287c0d7ca0b035f286c0d7cacf035f121c0d7cad3035f407c0d7c8df035f2d040d7c85f035f3c140d7c1af04530c34114c9d104530c2c114c511045334b4114c16504530554114cb4304533e2c114cb3104532d2c114c6ab0453124c114c5d904531ddc114c1710453263c114c7c904531894114c27f045309ec114c7e104530a9c114c097045319f4114ce4504530dc4114c351036d06be0c781af969206be04181af895e06be59a81af8ff606be43981af943e06be51181af835e08a60d98229931608a6184822982ce08a648d8229965e08a63018229892608a611c82298a1e08a63e082298f9206d613f81b5812e09ea0d9c511092506be04181af836a06be14d81af835e06ce10481b38a2206ce17f81b3831e06ce5a481b3810606ce25a81b3967e06ce25b81b3966a06ce3fd81b3901a06ce5ec81b3959e06ce5a581b38bb206ce0b881b38f9206ce2b581b38c4a06ce13681b38fc206ce30f81b38176041a0d7ca15035f2d240d7c083035f12d40d7ced1035f21cc0d7ce7f035f287c0d7cb41035f217c0d7ce05035f2cd40d7c223035f282c0d7ca1b035f237c0d7c95b035f20340d7cccf035f1fec0d7c0d9035f1afc0d7c3b3035f25740d7cd75035f36440d7c4b7035f35fc0d7cd8b035f36ac0d7c9c9035f36940d7c427035f37f40d7ce17035f1ae40d7c79d035f387c0d7c70f035f11ec0d7c719035f1ccc0d7c739035f3ac40d7c81f035f063c0d7cb3f035f243c0d7c4af035f2f640d7d00b035f288c0d7cacf035f121c0d7cad3035f407c0d7cac5035f3c140d7cfe1035f262c0d7c309035f2cc40d7cd01035f05940d7c161035f059c0d7c14f035f23c40d7c687035f3e2c0d7cd2d035f03040d7c465035f0e6c0d7c95f035f2d2c0d7c6ab035f0ec40d7cd71035f15b40d7c777035f1b740d7cd89035f1b5c0d7c3a3035f105c0d7c41b035f37ec0d7cdf5035f384c0d7ce0f035f1c2c0d7c707035f1cac0d7c727035f0e7c0d7c39d035f3abc0d7cead035f06bc0d9c4ff0367151c0d9c5c103673de40d9c76303673bac0d9c421036721ec0d9c1a30ad506be5a181af966206be59a81af8bb206be29581af82e206be1c881af8f9206be31281af8fc206be0d78896831f28540c7cb49031f020c0c7c4b5031f2cfc0c7c90f031f3b440c7c4b7031f35fc0c7c4a7031f12bc0c7cb35031f1fec0c7c80d031f03640c7ce1f031f333c0c7cbd9031f38140c7d00b031f21cc0c7ce7f031f287c0c7ca0b031f286c0c7cacf031f121c0c7cad3031f407c0c7cac5031f237c0c7cf05031f2d040c7cfe1031f0e0c0c7c3dd031f05e40c7c9a5031f2d2c0c7c6ab031f15b40c7c555031f0b740c7c7b1031f1ddc0c7c3a3031f04dc0c7c18f03670e440d9c52103670e2c0d9c38f0367143c0d9c98b0367) (ReplayFast.packedGroup 6 0xa9e4f682a78f0e23420d0c203034312dc0d0c947034310bc0d0c75f03431d740d0c991034314b40d0c30903432d0c0d0c391034314ec0d0c2450343151c0d0c9cb1141063e5a4818f8106063e5a5818f84f2063e15a818f966e063e439818f8452063e449818f845a063e0d0818f82ce063e348818f86ca063e48a818f8f92063a0d0cb490343020c0d0cb4b034309e40d0c873034308a40d0c893034322640d0c1a1054f059415345499f2212262c38fda854f1554153c915054f1ec4153c7c9054f08cc153c105054f200c13f41a184f2068676881a19696068611481a1810606865a481a1968606867c581a1854e06860d08489900612262aa8489922a08aa0d0cb4b03432d240d0c083034324540d0ca1503432d2c0d0cad30343407c0d0cb490343402c0d0c48703431aac0d0c7770343263c0d0c873034339fc0d0ca1f03432d040d0c08303430ad40d0ce45034336c40d0cb37034327240d0ca0b0343286c0d0c8df034308a40d0c89303432cc40d0c8f1034323cc0d0c89903432b3c0d0c54b0343381c0d0c2f1034308b40d0c90f03432b140d0cf05034315240d0c85f03431cfc0d0c3b3034325740d0cd750343362c0d0cda503431b6c0d0cdf9034334040d0c687034334b40d0c4650343257c0d0cd710343361c0d0cda103431b640d0cdf5034338540d0c70b03431cac0d0c39f03433abc0d0cccf0343256c0d0cd91034336a40d0c6fb0343009c0d0cdfd03431e4c0d0ce1903431cd40d0c71903431c440d0c73303431ce40d0ceb10343207c0d0c0d9034315540d0c7c903430a140d0c4890343172c0d0c1050343040c0d0c01f034323ac0d0c1610343053c0d0c1a10da9152e12587b08a93387c2a4c5550a931f242a4c7f50a931fcc2a4c2850a9318642a4c1030a93202c2a4c97d0a9312dc2a4c0590a931e1c136448992b6122639f8489876612264ae84899aea12266c884899b52122637d84899bfa12266c584899b4a122636d84899bf2122670c84899a02122634384899a5a1226232848992be12266b884899b0e12266d084898db212266fa84899c2a122638884898e66122639c84899d6212260608489873612261d884898dba122620284899c22122638684898e5612261cf84899d5e122676584899dc6122638284898e4e12261ce84899d5a122676384899dbe122677e84898e9e12267988489804e12263c984898e6a122638c8489903e12263a984898852122621f848988c2122676d84899df212263a584899e5e12264dc84898ae212267bc84899ef612263b3848992ee12267ca8489924612262b98489803212267968489825a122641b8742854f08cc3d84279942a09e65a48279943e09e65058279943609e65a5827985e209e6768827990e609e60418279845209e644982799a0209e61168279921e09e680582799cfe09e6243827995a609e680f827991be09e64ad8279968209e642f82799e0a09e62448279861a09e62fc827993a209e618582799afe09e610382799b6209e66968279913209e60b28279829e09e66c782798dfa09e609382799f1609e64ae82799aea09e635582799b1609e63bb82799b5609e64c782798df609e62a4827984f20a9e38e82a78e3e0a9e3c882a78f160a9e24b82a787760a9e49382a79c0e0a9e59782a78d8e0a9e6cc82a7914e0a9e29d82a78a7a0a9e10a82a790320a9e34682a79b4a0a9e6f682a7999e0a9e36d82a79bfa0a9e6fc82a79c2e0a9e70982a78e220a9e23d82a78e320a9e40e82a7939a0a9e2d282a786c20a9e2a982a787520a9e49482a7996a0a9e08182a78d7e0a9e02682a78d0e0a9e21082a788ca0a9e41082a792be0a9e6b882a79b0e0a9e6d082a78db20a9e6fa82a79c1e0a9e38682a788f20a9e39c82a79d620a9e76482a79dc60a9e77d82a78e9e0a9e2a582a79dbe0a9e76282a79d5e0a9e1cf82a78e560a9e72382a7854e39122d2c2150b4b37b42d2c85f0b4b08742d2c0770b4b0dc42d2cce70b4b0d44163454b91d6152e1b0854b9372152e1d4854b9e5e152e081854b8e96152e026854b88423bda2a4ca150a93287c2a4ca0b0a93286c2a4ca230a932d242a4c2290a9321cc2a4cdb10a93237c2a4c4890a9327442a4cb4b0a932b4c2a4d01f0a93402c2a4c4870a930c2c2a4c1650a932d0c2a4c6ab0a931ddc2a4c98f0a933e2c2a4c0830a93224c2a4c8990a930c342a4c2f10a932cc42a4c22d0a9339fc2a4cac50a932d042a4c65d0a9306d42a4c5ff0a931f942a4c68d0a931e342a4cb2f0a930b342a4c5490a97152c2d2c2590b4b06042d2c3710b4b163c1de454b8bfe152e597854b859a27322a4cb410a9317fc2a4cb2f0a930b342a4cccf0a9322642a4cd2d0a9335fc2a4cd010a93243c2a4cf050a9322242a4cd990a932cbc2a4cce90a930bc42a4c85f0a9337ac2a4c48d0a9309642a4c53d0a9306042a4c3710a930d442a4c2c70a930d842a4c55f0a93154c2a4c5f50a93164449442c79c0e0b1e4ad82c79b1e0b1e09382c792ba0b1e6ba82c79b160b1e6d582c78df60b1e6d282c78db60b1e6ff82c79c2e0b1e37e82c790320b1e39f82c78d0e0b1e23282c792be0b1e6b882c79b0e0b1e6d082c78db20b1e6fd82c79c260b1e38882c788f60b1e38c82c79bea0b1e70782c78e1a0b1e23c82c78e720b1e75882c7903e0b1e41082c7965e))))) (q (q (q (ReplayFast.packedGroup 6 0x39140d0c6b503433b7c0d0c2b5034316ac0d0c01903433b140d0c2090343249c0d0c6370343229c28f40e59692039650a80e5943e039650580e59436039651180e58452039604180e5831e03961f280e5968603966d880e591be03964ad80e5934a039609380e592ba03966ba80e59b2203966c580e59b56039637d80e58dfa03965a580e595a6039680f80e5a016039624380e58d5603963bb80e5931e03967c580e587ba039676880e590e6039644980e59a02039659880e5845a039648780e59cfe039656280e59682039642f80e59e0a039608480e5869a039647580e58342039613c80e59c0e039640c80e58766039647680e581b203962aa80e5939a03966fe80e59c2e03961fd80e581e6039666780e581ca0a9e35f82a78c6e0a9e34382a7854e169623285a58e6a16964af85a58e3216966b885a59b0e16966d385a58db616966fc85a59c26169638885a58e66169639c85a59d62169640f85a59042169628685a5818216961cd85a58762169636b85a58db216966fa85a59c1e169638685a58e5616961cf85a59d5e169676585a58ec6169677185a59d5a169677d85a5873a16963a785a58e4e16964dc85a58e0a169679785a5880a16963a585a58dba169677b85a590aa169676f85a5914e3b12286cce90a1b1434673454b9b2e152e42a854b935a152e049848e81e7200c079c0f304fd0fee44983fb8e3e0fee3c883fb81ca0fee66783fb8d220fee34686c6876712bc1d9c53b076715542be42a79c8e0a9e72282a7856a0a9e2df82a7861a0a9e0da82a784120a9e417879a84f32d2413ccb4b04f308a413cc08304f3155413cc279054f0904153c9cd054f12bc2be4279969609e65a482798ff609e62aa827997b209e61148279810609e6439827984fe09e6140827981d609e61848279861609e61048279840609e6125827984da15f20d0cb4103430d340d0c3dd0343217c0d0cf0503432f240d0c6170343333c0d0cb2f03430b340d0c0e50343381c0d0c7fb034315540d0c9d5034327340d0c27f034303ac0d0c30903430c2c0d0c2010343081c0d0c24b034321ec0d0c3fb0af9039659780e5817a03961ee80e58212039647580e591be03964ad80e587ca03965a180e5934a039609380e592ba03966ba80e59b2203966c580e59b56039637d80e58dfa03967c580e59126039668080e59662039648780e59cfe039640c80e581ca068672381a19c8a068647981a19392068647881a1856a06862df81a18b2606866fe81a19b4a068639f81a1861a068607581a19c2e068636d81a18d0e068665a81a19bf2068623281a18182068670981a192be06861cd81a18e2206866b881a18762068623d81a19b0e068636b81a18dba068638c81a18db2068620281a18e02068670881a18e0a068638681a188de068623c81a1874206861cf81a19d62068675781a1903e06863b181a19d5a06861ce81a188d6068621481a19c3e06863fd83bc81cb237c072c95b01cb0f94072cb4301cb2694072c12701cb2574072cd7501cb3644072cd8b01cb36ac072c6fb01cb1bf4072c81901cb0f74072c10901cb23ac072cf8b01cb224c072cd0101cb2cc4072c90f01cb39fc072c1a101cb206c072c71901cb039413ccb3704f323cc13cc9c904f323c413ccdfd04f3369413cc73f04f3385c13cc6db04f31a1c13cc70f04f337e413cc46504f31ccc13cce1304f3257c13cc73904f335c413cceb104f3361c13cc81f0b49039673f80e592b6039609380e592ba03966ba80e59b2203966c580e59b56039637d80e58dfa039640c80e59036039638c80e581ca09e62df82799bfa09e607582799c2e09e665a82798e1e09e635f82798e6609e634382798e7209e623282799d6209e64af8279903e09e66b882799b0e09e66d382798b4a09e636d88b883432cbc0d0c0bd0343224c0d0cd0103432cc40d0ce7f0343237c0d0ce1f03431fec0d0c7f5034303640d0c5550343068413cc2b504f316ac13cc5930779068659781a1921e068659b81a1836606864e481a191e206861c681a1914e06861be81a18ef606863b581a1803606861b881a18b1e08e20c7ced1031f28540c7c873031f020c0c7c229031f224c0c7cd01031f2cc40c7cb4b031f08b40c7c90f031f2d240c7d00b031f39fc0c7ca1f031f282c0c7ca1b031f288c0c7cacf031f121c0c7cad3031f407c0c7cac5031f237c0c7c95b031f2d040c7c85f031f3c140c7c279031f0ad40c7cb37031f39140c7cdb1031f23cc0c7c9c9031f23c40c7c027031f1cfc0c7c3b3031f1a1c0c7c95d031f35d40c7cd91031f36a40c7c6fb031f37f40c7c793031f152c0c7ce07031f385c0c7c735031f1c640c7c1a1031f35fc0c7cd8b031f063c153cda5054f0014153c0b9054f0424153c34d054f1b6c153c8eb054f37e4153ce13054f1c44153c733054f1ce4153ceb1054f207c153c587054f2d0c153cf8b054f2694153c465054f1aac153c95f054f1ddc153cd71054f263c153cd87054f1694153ce1f054f0a9c2e0c4a90b831fd42e0c7f30b831fdc2e0c75b0b830d942e0c60f0b83186c2e0c1b30b8315142e0c80b0b83059c2e0c6970b831a742e0c76f0b8318042e0c8fb0b83226c2e0c8070b830a643f845a58e1626822c3c1650b0f101c282c42d0a090a9e70f82a78fea0a9e3f982a783660a9e4be82a79016) (ReplayFast.packedGroup 6 0x2d34078c07d01e300cc078c32101e31f24078c45101e305cc26c40c5817a031650f80c59682031619c80c58aaa031616e80c5810603160b880c5922a03163e480c5911e031613f80c5842603161b080c587a6031608280c582ce031632d827281672cbc059cb4b01671554059c2dd0167020c059ca1f01672d04059ca2301672044059c80d01670314059c4d501671ec4059c57d01670fac059c0f101670684059c21101671ecc059c27f01670484059c0b3045305144c141a1969606862aa81a18afa06863d881a185ba06865a081a1965e068616681a18472068628b81a182e21b82078c39101e30e2c078c52101e31f7c078c4bb0611031640680c59446031650f80c59682031659780c5859a03165a580c58aaa031616e80c58106031606280f18a6e03c607881a1847206863678adc81e70e24079c4b50a5d03c65a580f1965e03c640680f1818a03c60d080f1902203c651180f185ba03c650f80f18aaa03c610880f181e203ce079861881e32d04078cb4b01e30b74078cb2f01e31554078c21101e30a04078c09901e309fc078c18101e308a4078c0f1099d08b6410822d9df608b63a7822d9e6208b677b822d8e9608b6797822d8ae208b6779822d8e8608b6796822d8ae608b62cb822d9f2a08b67cb822d9f1608b621e8774845315bc114cb4b04530924114c0b304530c34114c51104531484114c3a9045317640dec7c106c103160d080c59446031650f80c59682031616680c5969603162aa80c585ba031604180c58f6203162be80c587d6031625380c5837a031610880c58f66031613f80c5818a08a60598229828a08a6598822986c208a64ea822981ca08a62748229872208a61c582298a4226c20decb4b037b0b740dec083037b08e40dec371037b1b3c0dec58115b9068651181a1943e06865a081a1859a06865a581a18aaa068616e81a18106068629e81a1819206862be81a18f66068625381a1847206861b881a18d9e06862c08adc831f15540c7c203031f12dc0c7c9bd0a5905be190869281cb05bc072c1750c05020e5a480839696020e04180e58aaa24c2041ca15010721cc041c08301cb08a4072c89301cb2d2c072c22d01cb287c072ca2301cb2d24072cb4101cb063c072c3eb01cb0f94072cb4301cb03940d0cd7f0343080c0d0c4b703431d7c0d0c75d03430c240d0c52d0343175c0d0c4ab034319b40d0c7db0343059c0d0c0fb034313b40d0c80703430c4c0d0c6f50343248c0d0c1bd03a1039643980e58106039611480e59126039659880e5969203960c780e587ba03961e980e584f203965a580e581ca06861b081a183420a9e66782a78aaa0a9e10980f284f333a413ccce704f323c413cc11f166d06865a481a1810606865a581a1834209e625782798a7609e62aa857c83432d240d0ca150343287c0d0ca0b0343286c0d0c2290343020c0d0c18f03430f940d0cb4303430f4c0d0c3dd034303940d0c36103432d2c0d0cad30343407c0d0d00b0343121c0d0c6ab03431ddc0d0c98f03433e2c0d0ced1034308b40d0cac503432d040d0cf05034107be1b881ef894e07be2a8857c836721540d9c9ad091d06a639381a988d606a672381a9885206a64e4892e834302bc0d0c8730343224c0d0cb310343217c0d0c55503431f240d0c213034309fc0d0c28503431fec0d0c7f503431fcc0d0c1a103533bb40d4ceeb03530d440d4c34703530d4c0d4c1ef03530dc40d4c38d035306cc0d4c1a904f3053c2df41ef811a07be04c81ef84b207be05481ef856a07be59b81ef8d4a15120d4c375035306cc0d4c38103530ad40d4c5bf03530dc40d4c5f9035305840d4c1a91699068673f81a19b62068646f81a192b606864d281a1824e06864ae81a19aea06866c881a19b1606866d581a18df6068644981a19a02068606881a18d7e068634381a188ca06864af81a19ae206866c381a19b4e068636d81a19bfe068606081a1873606861d881a18dae068636c81a19bf6068670c81a18dfa06863c981a191da06866fa81a19c2a068638881a188f6068638c81a19c0e068670781a18e1a068623c81a18e72068675881a1903e06862a581a18dba068620281a18e0a068623781a1873e068675781a19d96068677181a18ea6068605781a19662068648781a19df606863a781a19e6206860d081ef9ef207be7bd81ef933607be4bb81ef924607be00c81ef8d6a07be23581ef873a07be75681ef9d8e07be76f81ef9dee07be3a581ef9e5e07be2b881ef8ece07be7ca81ef8ae607be79681ef8e8607be77981ef9db607be76081ef9d6e07be45381ef83de09e61ba8279836609e61c08279856a09e62d58279858e0dc20d0ce7f034336c40d0c95b0343049c0d0c95d034335d40d0cd910343362c0d0cdab03431bec0d0c6bf03431a1c0d0c4650343257c0d0cd710343361c0d0cda703431b6c0d0cdff034303040d0c39b03430ec40d0c6d703431b640d0cdfb034338640d0c8ed034337d40d0ce1503431c440d0ce0f03431c340d0c47903431ce40d0ceb103431b740d0c40503431c140d0c46f03430e7c0d0ceaf03433b2c0d0cee303433bec0d0c74f03431bf40d0c793034311ec0d0c7190343207c0d0c7530343084c0d0c90f03431d8c0d0c9b903433ab40d0cf2f03430e740d0c74b03431c9c0d0c46b03433bdc0d0ce470343)) (q (ReplayFast.packedGroup 6 0xfa4373409d9b0e02766c4809d9afe027607083b0812f1f6404bc22f0fd9019e59880678de21b1a032c57500cb050c2be4025942a00960418025943e00965a080259446009650d8025941600965a5802585ba00962aa80258166009659a8025804a019610480658f5601963c780658312019618480659316019659f806582ca01960b38065966201965a18065862201963638065836a0196133806584e601961c88065932601962eb80658cfa01964b180658a5601964a080658a0201962a38065870201964468065863201961e3806582f2162a012c121004b02cc012cb35004b1c74012cb4b004b1554012c2dd004b2854012c083004b287c012cb41004b288c012ca1b004b282c012c809004b24c4012cb3f004b063c012c619004b15f4012c3eb004b0f74012c02500cb03ac032c0ef00cb039c032c7c900cb0c24032c9d500cb0394032c20300cb24e4032c38100cb061c032c88d00cb1f3404e4025969600962aa8025966a009630c802587a600961f2802587ba00961f580258afa009607980259262009659f80259012009638e802585ba00965a0802584f6009613f80258c4a00961e38025812e00963f08025832a009601280658386019600f806581f601963b0806586120196185806593da01961008065840e01962d9806580ce01960c880658d9e019624980658472019627a8064804b2d2c012c555004b03cc012c7e1004b02ec012c097004b2d0c012c2dd004b2d04012c107004b0554012c15f004b2cc4012c9b5004b22c4012c7df004b080c012c1a1004906565a581958aaa065659a819581e6065616e81958c4a06563f081958176065613d819584fe065604b81958c3206561f28195968606561e9819587ba06561f581958afa06564988195967e06565a081958eb6065630f8195820e06560af8195916206563ef8195832a06861c881a18a6606862d185e8831f28540c7cb4b031f15540c7c121031f02cc0c7cb35031f287c0c7ca0b031f286c0c7ca23031f020c0c7c931031f2cfc0c7c90f031f3b440c7c809031f39fc0c7d00b031f03640c7cccf031f1c740c7ce05031f0b740c7c5a7031f1aac0c7ce1f031f237c0c7cb41031f217c0c7cf05031f12dc0c7c4af031f129c0c7cd7f031f05e40c7c27b031f09fc0c7c625031f09b40c7c097031f187c0c7c617031f08e40c7c0f1031f0dc40c7c517031f2cbc0c7c6cf031f0d440c7c591031f16040c7c659031f2cdc0c7ce45031f407c0c7cb43031f3e2c0c7c777031f26940c7c98f031f063c0d0c3dd03430f4c0d0c36103431f2c0d0c1550343057c0d0cadd0343296c0db418f8f62063e081818f89aa192a0bccb4b02f315540bcc93102f32cfc0bcc2dd02f32d040bcc18f02f313540bcc56f02f306840bcc7c902f318c40bcc13302f305e4114c12b045308a4153c201054f081c153c511054f1484153c5d9054f0dcc153c03b054f02ac3564229969608a62aa822985ba08a6184822982be08a60b2822982c208a656e822984e608a636782298c0608a62498229889208a627f82298a1e08a601d86ac834315bc0d0c4d503432d2c0d0c555034324c40d0cb3f03430b740d0c58703432d0c0d0c1a104530c24114c30d0453057c114c5b304532b74114c27304531b3c114c4450c05068628881a193ae24a20c7cb4b031f15540c7c2dd031f15ec0c7c0eb031f0f740c7c309031f1f240c7c511031f275c4cf4121816604864068b3481e713542be40f18a2e03c60b88238818b2d2c062c555018b084c062c211018b2734062c361018b04e428b40b3969602ce48a80b3816603165a580c58aaa031616e80c5942a031650f80c59682031651180c59436031650580c5818a03c63e480f184f603c613f80f1878e03c610980f1842203c610780f186c203c659b80f1870e03c61e980f1824203c62aa80f185ba03c60c780f18a8e03c607980f1967e03c630b80f181e2068625c861881e31c7c078c76101e321b4078c20901e31e3c078c89301e30c24078c16711a503165a580c58aaa031616e80c5942a031650580c59436031651180c58106031605980c5818a03c644780f18e3e03c64ea80f1885a03c60b880f182e603c624980f181e206864e781a1831e06862a381a1939a06861f781a1870206860d08229967e24c20d0cb430343185c0d0c27303431f340d0c7610343059c0d0c6f10ab503165a580c585ba031606281a1969606862aa81a18f92068613f81a18426068610881a186c2068628b81a187a6048625781218a7615fa062c603018b1b3c062cb4b018b1554062c2dd018b160c062c9cf018b145c062c9cd018b0a04062c27f018b023406240f1966203c60aa894c818b2b74062c661018b1f9c062c7b1018b039c12940b3969602ce2aa80b385ba02ce50f80b3968202ce51180b3965e02ce16680b3817a02ce05980c58bb2031628b80c58c06031627f80c589fa031610880c5830203162e180c5922a031614080c581a6031606a80c58f92031604c80c58126031607280c582ee031626780c580a603165a680c580fa1362059cb2f016702cc062c0bd018b288c062ca1f018b2d04062c2cd018b2d2c062c555018b0b74062c0c501e31cdc078c49301e308e4078c28101e309fc078c4ff01e313f4078c18101e3068c078c09901e3024c078c0d301e3133c078c05301e3) (q (ReplayFast.packedGroup 6 0x2ccc01dc809007723e401dc2dd0077155401dc4d50077033c01dc619007716cc01dc9b30077146c01dc5110077132c01dc6cf0077178c01dc453007710dc01dc65b00771ab401dc133007501460288b4883bb23fc59f41af84b61d6a065c407019710b423b407186ce01c629b8ad680a30144038c9a700e301c4065c367019714dc56b407196961352028c3e500a32d2c028c9a700a326a4028c16500a312fc028c05f00a31e54028c36700a314dc028c7a500a310bc028c39700a30144038cb3f00e32424038c8fb00e31774038c07101972ccc065cadd01971b3c065c0cb035f06bc0eec7fd0c9906be15a81af966e06be29b81af86ce06be56e81af8d9e06be50d81af941606be25481af966206be25f81af841206be17981af8c1206be49681af870206be28881af8a0206be1ba81af8f9a06be46881af8c3206be3c581af8f2206be25081af8d9606be3f881af904a06be452837e819714dc065c7fd0197200c08c407196660092028c7a500a312fc028c79500a314dc028c53b00a314f4028c36700a30594028c9a700a3017c028cb4b00a31e4c028c91700a3181c028c20100a32d04028cb3300a32b74028c6cf00a30094028c4bf00a30e5c028c4b500a314bc028c54700a313f4028cb3300a3245c028c20900a32cc4028c3e500a326a4028c1af00a325fc028c0e500a3171c028c47700a3101c028c36100a3200c028c10500a303fc028c3e100a3032c028c07100a301440eecb2f03bb1c7c0eec63703bb17fc0eec79b03bb20b40eec21d03bb077415441af897e06be1f281ae8f4b2854599442f872e10ba3cacb4b09a919ce33982508f2726a43c9c5d71665059e0b38b3286b32b5c1acc35915b91e1e76087878e961e1e7708ef68efb23d459c43ed87ce0fb22b2cb2715ad09c62b2827184e204123afcb370ebf39143afc9c910c11d761cc8b308eb714dc5a4428385061d6e5ce827c8eaf01c4305474d96961d360c987318b0208e21f0c3e10fa51cb64b38b4086b70e9c1adc35b0f3504860b9812182920482391c1670e471c7412c471b964e2b6a117c22f167d06561f281948e0320b43a046f596661bd638f85be873318fc363439787320e5a0a3c547028f08e40a3c1470bb50f8e1f186f592b22d0a379c8e50de7151c379cbaf0a591b9e3ee86e797961fb232fcb430cbf2c8c24dc65f1685107624d841d883a1b1a36ac2b30dab082c30546b99da61ae64858ed08d671f64349c2db06c515e659f857987d215e2064c0c9137519762a9857a8a07140c32ec3d30af5040632e81018186040605781018f9204061e681008cbb03fc32ec1070cbb033c1e6465982ea0db232ac69f0cab0b4c159464b898e1e520a2c107028b051409043d1815a0f421dec3bd1691190e104891e8c3f1e2c391403d807a364230ac03d1b1d049e093895c831b25c40c6c975169d059e3988167965e059e0c681678e5a2cd20acc15902cf2cc40b3c6f302cf059c59c400d871e00322fcc71b166517ce49a8b348863258c21845f18caa2cca18cc319169511462288b30893b127459a45e9939e2d222a7c7b3166908162a78b3480bb081402e45dd8c3a216a2ebc0b71131170e50a88b28b83185445f44a5894a2cca256c4ad169116fe2ee8b32868f030c1a342cd89ca0b320c3c1871669169e4c58b388b4b0824456458b918e2cc22c3c5890b7115c62ac83608ab72cdc2adc2d50ab71614158454b94262b5a163cedb058f3b74163c2c71da5136622a85e089ab2d2426ac3e50f4911962aa84cc813b1cfc04ec687013b119404ec95f013b387c04ec0d9013b1c2c04ec0c1013b1cac04ec39b013b0e7c04ec3ad013b027426aceaf09ab368426acec509ab1b6426acedf09ab37d426acefd09ab383c26ac74f09ab1c1c26ac8d91371134e40489c0899b0d9c2bd431985c60c62264c5db09932e742f04027804e13263ce84c9824e13264ae84c9807a13266c784c99b52132637d84c99bfa132670b84c98e6a132638c84c98e7e132634384c988ca13264af84c99aee13266c584c99b4a132636d84c99bf2132670984c98e22132639984c98e72132675884c9903e13262d684c9873613261d684c99b0e13266d084c98db213266fa84c99c1e132638684c98e5613261cf84c99d5e13263b184c99d5a13261ce84c98e4e132638384c98e0a132670f84c9880a132634784c981b2118a261c5630bc112ee2aa863089573b14255cec109573b7c255cedb09573bf4153448f92de1322228c677089318e436343fb90be0fee3598b4080cf02ec033c0b700cd08263da820984122ce21b3c36709a50fbe3ba8f9687d70f945a443b38d9e2b721d4c71711190bae5a582eb85d6122a1c8cb410723107c26643739bd60dce10a8dec86a72cc41a9c2bb11ad051607f8145828a041a115c20f04550d1e1ee83478a7a0eda18cc55509250c4e276831389be13ca163ced1058f242c38442a79df20a9e24282a78342070a136c65b091508be3f7822f97da1f6a114c0771255070e4c781c3921e070e79789b8822f287c56d410f821e045a0dbc485036f26e40dbcf2f03431d2c0d0c4830343239c77941958aaa15fa0c8c3930435063e0ed81b2830f095c0c3cb7f04a505e65a4817987d615d20afcb4902bf0f942ba41439682050e44084c2824301c41b040e592622d22059cb490167) (ReplayFast.packedGroup 6 0x15e625c857993ea15e24a3c3d3117925065e9881492732d0449ccf05127310843b1433587e20d4a157cf05055f1d4c157c2af066b0e8c19acb41066b23ac19a46878d0e0eba3f6c7ed12732f0c3ed4937869a1d8a49ac22d126b263c49ac7770d55029e5a080a7943e029a43aceeb0ec51a1643a88b68b3b16743424335917e0cd619a8370914322841d8491f8e4e247e6c3891f8e0e247e6d0891f914a383a43ac91f087d1b6635f86d98d0e1b661d786d99ae21b666c386d99b421b6636b86d99b321b661d886d9905a1b661cd86d999d2030204ac875012b033c04a41db83b60dc22fec6d90bfb222c2fece0f0bf907fe50f871a80ff12c403fc52f00ff07fc03f493187a624c61ee810c925f14b4497c4bf0ac924b6475892d800607a2495c22513a501e603c83608e9b05ec3a6492784260a0a205cb430817102c42045bf966616fe3d585be923f10142144917875e245e343891788b2245e681891791e2030237ec6fd16651d2e3a5885e922712dc44c490f87360ec20afcb4902bf12dc0af490b854e0d8a292c3210a4908a60b9822984520d8247ac57d11eb047430c48bf9e0a22fe5a088bf832622fe1a888bf855e22fa479c46f073d22e636e88b9873a22e620288b9911222e621488b99d8e22e621f88b88063070401846fd898e1bf2476c22106c122b659988ad841222b6456895287c70f8c30c409b855a026e04d860a91b3366446cc1db1b2d235e1ce88d79112235e76388b691ab22b43cc48c79116231e6d886d8917f1d8c1d148b99dca22da007cb2f001f1dac007c77b001f003c45cc015169922de23088b79dc222de16388b39dfa22ca00dc01b165d22ce1e081b6915b2f343cd48ab896a2d223a1c743110d22562e485288bfb3f842fec7070bfb1c9c2fec39d0bfb22242fecec10bfb3b6c2fec1b70bfb0e8c2fecfd70bfb3f542fe46738ce61aaa432c70511291e96395839f873e21923bccd990ef31de46cb4783967e1e0e768878380221e0a079cb4901e7155407942a7967e0a9e76882a791460a9a3c3c2030b4d043e674810f821e339a3c1cedf0f4907863c181e188c2078635c81e19dc21e1a0ebcd9903af365c0ebc1e103ad229636c888a8ebf1cac3afc7270ebf0e7c3afc39d0ebf21943af48a181820e6a0c7cd99031f063c6cb48998aaa186244bc239112f15441b848958e4e208e1ce888883af075c5a6432f95b20cbe19786888ebf22243b14115822a339a33fc6dd080918362aa80f286ff2aac56c431d96660c763d7860c8447088c3af402786fe009e18e80278cfe009e1118026858f0c7416343af8cfe0eba04ec223013b19fc04ec31d013b0dfc04e422d86fe08b20d4c22303511e0e18e878386fe1e0a19ac37f06690df633f837d863a0df61bf837c825b088c096c67f025b0c7409646b584461ad633f86b487ab19fc1ea43bf8cfe0efa23fc37f08fd0e6e33f839a80170c740054709863a1c223aac37f0ea9118618e84608da7088c369c67f0da51e761bf882288c719fc231439584460e5633f83948e330c7438c44158cfe10561118414880b088c20243fb87f61e76111879c8f13088c3c4c3fb0f11222e1118df491130c74756488786fe3cb201ec03d1b51049e0938d76910300f46d5487b844637e2436c2231bf9219618e8eae90c30c74758485f86fe3cba42dc37f1e6120be0938d748f2b3ae43cac8ab1d6d1e1e77e879483cb21942bd411599d2045608a81e48dcb02bc372476386fe1d8e76587639d8e1d8e77287639df61d8e3a7876387821d8e4dc87638ec61e1e79787878d721e1a189c38b062520662aa828080ff0e1403f47f7870a1fde1c78198828b05640a2c6f7028b05142c547f1966a1fc605b82588fcb02341b847dd841e0f0a3daccb50f6b2e1465b47b3931a35a23d2cec10f2b3b6c0dbc37f036d1e4e41b8936836f3be40db478b96621e2e31f86c88e5f2854397cb2315b51bf659986fd8a3e1bf65e687988c2b131c30ac8a50edd0fee01e83fb9b621bf201ec127007b00f41fdcd7507f718541b9c0e11afd088e111837386e62cd218ec3fb063b2cfc18ec85f063b0c745a04127824e19fe696867f82b234aa18ec67f063b0c7459746af870e100a153cedf054f3b04153cefd054f3b6c153c3c1054d19ce4c787768ccf0e5c333c38b0ccf2d04333c63f0ccd006e3bd801b80361daa0e1c37f0387191c0e1cefb03871d3c0e1c75303873b1c0e1c56d03873f840e1c3a30387070c339c7630ce71d2c339ced10ce73bdc339c90b0ce73b0477041e99ef207a62478f7a83cb1abc59b405b83d2016e02d81e48c8f3b2c323cee30c8f3b94323ced10c8f242c76245498c8e152643e83628a03135c280c7750a033e542a444e3817619ca192c88b0649128632d85e0855712f4155447789ba11de271837088a718dc229c72f074d0e661cc8b30886f064c21bc17b086f1e0421bc777086f067c1d1442f874e10be13b879686ff3ca41bfc3971e4d00ee01d8b4a80a31ebc1d3403b86fe00ee5a4803b87ca00ee028803b966a00ee4d3803b872e00ee269803b8c2600ee3fd803b85ba00ee2aa803b88ca00ee3f0803b807618921bfcb4906ff0f941bfc05106ff2cd41bfc9a706ff05941bfc0bb06ff1a341bfc7e306ff04141bfc39706ff134c01dcb4900770f9401dc1650077081c01dc2010077)))) (q (q (ReplayFast.packedGroup 6 0x4ee119813b9cfa04ee70f813b9c0e04ee4e4813b807a04ee70b813b8e1e04ee722813b8e6604ee39c813b87f604ee389813b8e3204ee6bf813b999e04ee06c813b8d7e04ee59a813b87e204ee29e813b821e04ee060813b875e04ee37d813b9b4a04ee22c813b9c2604ee385813b8e5604ee1cf813b9d9604ee39d813b8a7604ee80f813b890e04ee5a5813b8d5604ee2aa813b909604ee2af813b881e04ee475813b81e204ee1a6813b832604ee3d9813b9ae204ee6c3813b844604ee411813b827605167c581458ec605164c781458eee402a09dc3eb0a0902260978089966a0226044813b80be04ee5a5813b89a204ee09d814595b60516367899e82770d9c56b4089825e022659a808996920226408808987e20226044813b86ce04ee246813b842204ee09d814584c205162f4879c82772cd409dc81102770fc409d4089825e022659a808996920226408808987e202265998089899602265a080898112051624681458226051610881458276051617281458dda05161308145902a05161ee81458afa0516378814586c2051638181458b1605160b4814582ee05165a5814589da132209dcb350277051409dc8150277255409dc6f102770f7409d4145891a05164b4814590c6051659a81458bd21d52044ce7d011304bc044cb4901132044044d00b0113217c044c27101130b94044c0e501132054044cb3f01133b44044ce1f0113381c044cdb101132ccc044c26501132724044cd7f01132d24044c12f01132044044cccf01130364044c6bf01132cd4044c3f1011314f4044c10f01130304044c3af01131bec044cda501131164044ce1301131c2c044c4cb01132d04044c6f101130cd4044ce4501131cac044c39f0113340c044c39b0113361c044c2230113208c044cec701133b7c044c03d0113385c044c70f011311e4044c7390113191c044c58b011302240a2c3fb028b1c4c0a2c719028b207c0a2c271028b14ec0a2cf05028b407c0a2c487028b2d2c0a2c6ab028b0b9c0a2c777028b263c0a2cad7028b286c0a2c8ef028b243c0a2c6dd028b10140a2c429028b10fc0a2c461028b0b1c0a2c22d028b0d340a2c8bd028b1f240a2c361028b11fc0a2c14510c315bc430c07710c309f4430c08d10c3007c430c6f310c301a4210485f9692217e097885f9022217e59a885f87e2217a09dcb4b0277155409dc84b027704ec1b0485f966a217e29e885f8a76217e4b4885f9096217e2f9851781e20d82097cb35025f2d24097cb33025f0564097c157025f0554097c153025f25a4097c2e5025f0394097cb3f025f145c097c211025f17cc097c281025f09fc097c12f10bf023442fc1a510bf026442fc0e910bf03ac42fc03910bf186442fc71f10bf185c4644517966a145e5a585178fe2145e0728517967e145e2f485178a2e217e44782728fe30f743f8c53d0af5099659a82659692099659b8265857609961328b4a82e705cc597479d966a1e761b3879d891a1e76109879d96961e762aa879d8a8e1e763aa879d8de21e764aa879d8afa1e761ee879d8e061e761b0879d82d21e762c784c88ecf0d9c3b3c4b90af91d5659a875582a61d564aa875585ca1d561ee80c488ff2cd423fc7f108ff094423fc213138509962aa826487df3b041f7cef707df3b6c1f7c74b07df3bcc1f7c4d707df1d0c1f7c3ef0ecd11f623f847c8b2f1d542cb47678f3a165a36dc7550ecd12062408886884f2204213403d807a1b6a42dc8810db5049e0938d8c905f20bc6c646fb824e362a1d6c82f1b150e6e1cd83ac890b121442d44838906217a1d0c3a110c1109e213886c8db71bec436441b883621ea22cc6db10f50ebe22c83ae877b0ef459a417b82f622fa4a0c96516690cd619a8b30828f051c5a548af915e2cd233dc67b166907761f281dc8f0f1e1c59c489991322d2249fc8091671247647b8b38922b24545a447dd932a24720a9c7dd167101760a9805c926f250459c41e583ca2d22264c4c916951b9e3738b3e85e30bc45a4411382262cd21fec36707f90fe61b383f884cb099459b45019c1e14066c38500924b24fc492c94906c513c6278837091173b8c445c6471da5105e20b888a8e9f1d3c42d47398e722182473cec111cf3b24473cee511cf3b7c459cedb116520ce1a887628f272d0c3c9c9510f271bac32f41a1833a0686419837081030684040c793010122e67bc88b99ef622e64c088b992f62d3a2d8c6d506e116b648786dc805716b4015c02b0b6121d643a8860915f05f4457c21704b11d4e4a288ae87831d4c1e0c3c11173239c77d488996822226782893683bf2cdc0efc11103bf077c159467b857619ea345ccb50d171a2c65b45019b422292040c85f0103221c280405d810201722fecdb10bfb1b5c2fe482997ce20523f0c7990fc320a43f04779966e1de672287798ef2222639388b890eb1ccc39c47dd97ba2052342c3350d0b132c5a040b5816a251a1d8c54104a107765a181dd87da07761f481dd83ba20021cec39b073b0e741d8c3b10d0b2224342c6dd0d0b3b1c34243b58c2e2342132cb3504cb083c132c2e304cb0ed4132c27f04cb0a04132c84b04cb14f4132c2650fbb164c2af416b9e0605ae0b58874876b0aec3ee413d876a04f609e848a82e7015c492413b82d204ee245813b82ee04ee0b6813a82d305a40b9c1730275) (q (ReplayFast.packedGroup 6 0x4be1b3812f89222cca088cb3502232ce4088c2bf02230554088c8f9169504360cf810d86e2043641983a282171ff4085cb3502172ce4085c10b021b055402f410b966a042e59c810b857e042e401810b8232042e3678ada81131bc440a404f809e0226044810b942a2cca044cb3501132cdc044c2bb0113083c044c3c301130d9c56b404f966a013e05b804e80bb2d2402ec55900bb19a430c404f9692013e027805d966e0176187805d9666017659a805d85760176340805d86ce0176044805d8b560176265805d9682017633d805d830a01760be805d841e017625b805d8a7a0176497805d95ba017602e810b8d9e042e0ee810b8c32042e0ea810b8ab2042e1b8810b821a0aaa02ecb3500bb0aec02ec68100bb14f402ec4b700bb16ac02ecb3300bb0d9c02ecad700bb12fc02ec8e300bb250c02ec39700bb1f0c02ec7bf00bb0564342404f8c42013e187804f809e017659a805d966e0176044805d85760176340805d8cf601765a4805d966e017659a805d931201760a6805d82b60176169805d8b5601761b3805d830a01760be805d841e017615d805d896e017629e805d83420176497805d80ba042e277810b83be0662044c30f01132cdc044c1c90cf5017619a8280809f2d24027cb33009f103c027cb37009f0c3c027c04f00bb04bc02ecb3900bb1eac234404f9666013e097804f88ce013e59c804f966a013e15d804f915e013e25b804f809e0176378805d80ba022624e8089830a02260bc80898aea02260af80898afa0226130838e80bb2ce402ec4b700bb117c5a5404f80c2013e59f804f825e013e233804f966a013e15d804f915e013e25b804f88fe013e31d804f893a013e597804f830a013e053804f8962013e02e804f8b16013e088804f8216013e498804f8112013e02780fe88ff2cd423fc36708ff14f434244678412119e2338469967211a60ac882888cf2ce4233cb3308cf0824233cb3508cf0aec233c4b708cf2f9c233c06108cf2cfc233cb3908cf2cd4233c81508cf1bc4233c84f08cf0d4c233c63b08cf15d4233cb2f08cf0f7429f435386ce0d4e29e835389960d4e1a98b40825f2cd4097c2bb025f080c097c155025f04bc5a5440f881e119e3ff8b3888bf0d9c22fc53b08bf151c497440f8ffe103e59a840f966e103e187840f840616aa1f8c48307e31b6c1f8cf9507e315cc1edc74307b711a42404335966e0cd62ac8334871f22c41c7c9190a510c3e59a830f861e0e3e59c838f966e0e3e1698892866b155c19ac10d066b1b5419ac45f05650c3e3fe806884cb0f6c59f4261872e098623387de83bb20ec40b413b91d204ee001848e825f0b54187406997ba01a2044c4f701132d34044c4f909e101a659a8069816e01a659a8069811201a615f80699cfa01a670f80699c0e01a66d88069966601a61328069939201a601e80699c2e01a63878069857601a672280698e6601a639c806987f601a638980698e3201a66bf8069969201a60978069902201a6667806981b201a635f806984c201a61728069902a01a637880699a0601a634380698df601a66d2806988b201a670980698e1601a63958069873e01a676580698e7601a68058069827601a61f880699fc201a680f8069890e01a65a580698d5601a62b680698aaa01a626a80698eee01a61d180698af601a62f480698fe201a62be806981ca01a67c58069821e01a625c8069967e01a67688069818201a63238069873601a66c38069844601a6411806983ba01a60ff806984a601a6034833582ce0cd613883358f960cd606783358ec20cd613e8335916a0cd6428833594ae0cd6496817a84e30d84138c8eb111107fe10881ff84260aba0eecb3f03bb0fb40eecb4b03bb2ccc0eec4cb03bb07fc0eec6f503bb0774138c8ff04e31b3c138caab04e32cbc138c54f04e3151c138c4c904e323a4138c97704e3000c138c7cb0d65098609d8261969209860978261966a0986408826187e205120b4c63d0afd051659a8145969605162aa8145909605162bd81458bd205163f88145818a05161b0814584a605161408145811a03c209dcb350277022409dc2bf027739f409dce1f0277381c09dcdb102772ccc09dc26502770aec09dce4502772d2409dc12f0277204409dcccf0277036409dc6bf02770fc409dcd7f02770d9c09dc233027714f409dc10f0277030409dc3af027704ec0a2c271028b0b940a2c815028b1bc40a2d00b028b03940a2cd03028b0e6c0a2cd87028b088c0a2c82300d33b44034ce1f00d32724034cd7f00d3333c034c0d900d31afc034c3af00d31bec034cda500d31164034ce1300d31c2c034c72b00d30e7c034cec700d33b7c034c03d00d3385c034c70f00d31ccc034c73900d32cfc034c64700d30fec034c71300d31c64034cecb00d31cec034c4cb00d33c14034cb4100d3407c034c48700d32d2c034c6ab00d30ba4034c2e700d31ddc034c98f00d32b5c034c35900d312fc034ca1b00d3237c034c90f00d31b74034c40500d310a4034c43f00d31184034c2c700d308b4034c34d00d322f4034c7c900d30f94034c10700d309f4034cf8b00d3007c034c8b700d31084034cf7900d30e3c034c06910b904ee59a813b811204ee15f813b9b6204ee599813b84ca04ee15d813b969204ee097813b902204ee1b3813b899604ee782813b9682) (ReplayFast.packedGroup 6 0x2d2c0efc21303bf08440efc547094107265a481c9809e07265a181c9966a07261f28954837f2cd40dfcb49037f14f40dfc04f037f2d0c0dfc3e5037f22f40dfc40b169506861b181a18cea1522085c10b090d066e49a8486832f10dc24341858d56121a0bec781090d04fe77c813e82f3369421341779ae2049a0b9c3d30cb9057e0f78b4882b72aac56c414186c2050610b8146827f20dc1f841359b3204d66cb8135935a076a04dc09b0471013e0278135964e04d659c8135966a04d615f8135969604d60aa88f880ff234403fc20d0f99017e0ee8260809f2cd4027c0b7009f2cd4027c04f00bf2d2402fc53700bf0b1402fc43900bf01fc02fc05f026b1374381405f80fe017e5a4805f827e017e1ee805f966a017e027805f8a6e017e162805f8872017e246805f80be04d62dc81358e0604d62c48134827f2cd409fc04f027f2d2409fc537027f15ec4b4405f966a017e027805f9692017e29b805f858a017e03f805f80be04fe208813f884604fe0a0813f8af604fe05b813f827e12320a0c1dd02832ea424f413f842615c209acb35026b04d409fc21306c104d65a4813587a604d62ac857a80ff2cd403fc04f00ff2d2403fc53700ff15f403fc555169501de270858680bf1a4402fcb3300bf056402fcb3500bf013c02fcb4900bf14dc02fc2c500bf02dc02fc3bb00bf123402fc14900bf174402fc07700bf2ce402fc05f00ff2d0403fc14100ff24141d3405f82b2017e59a805f9692017e03b805f87e6017e027805f858a017e183805f9672017e599805f8a6e017e05b805f8776017e212805f89ce017a03bcb3500ef013c03bcb4900ef14dc03bc2c500ef02dc03bcb3300ef056403bc14900ef123403bc6f100ef04d403bc08500ef174403bc3bb00ef01dc03fcb4100ff287c1d34077966a01de29b8077858a01de05b807782b201de24680778b1601de03b807f80fe04fe0bb813f86c204fe1ee8954826b04d409fc13f02b710440adc4230d2905262818b4882830b140a0c6650283108c0a0c63f028302140a0c2c5028319940a0c13f0283104434a412f84aa2cd2088c8f71671043e0b98b4081b732d406dccb701b7034406d405f966a017e162805f891a017e10a805f85be017e2dc805f892a017e14f805f80be043e2a2810f8b4a0502062c149018b054417540878d861bfa03fc42500ff139c2dc407b819e249a038c461058d01a62e380698ba6223a030c3690925017630a805d9136131a027c069009f2d24027c4b7009f2d24027c04f00bb15f402ec5551695013e599804f966a013e5a4804f809e0176038805d80d20176088805d942a01765a5805d88be01760be805d80ba01862aa8061913201861088061832e018613e806181de074202ec7fd0221013e599804f9692013e027805d8afa01762aa8b4a809f01c4027ca15009f287c027cb41009f01a4027c203009f0824027c4bf009f2cd4027cb49009f0444027c53b009f14f4027c04f00bb056402ec81500bb2f9c02ec96900bb0b9402ecb4b00bb186402ec9bd00bb031402ec28100bb176402ec4f300bb124c02ec05d00c309fc030c19b00c30674030c08700c305c4030c22900c31fdc030c1fd00c3082c030c07f00c30d84030c07300f5013e5a4804f966a013e29e804f8a76013e703804f809e01864e4806180d201860388061942a01866d88061807a018670b80619fc2018650f80618406018673e80618412018680580618222018680f8061890e01861fd8061825e01866678061816e0186030810f909e043e59f810f9da2043e087815b8e7e056e5a5815b8d56056e3bb815b931e056e070815b8aaa056e06c815b8aee056e4d7815b8182056e7c5815b875e056e6b8815b824e056e6d2815b88b2056e709815b8e22056e23d815b8e32056e0ad815f9c3e057e385815f88f2057e39c815f903e057e0af8179811205e63df817985ca05e64de85c282bf387c0afc0e102bf01840afced102bf2cfc0afcb3502bf14f40afc53b02bf381c0afcd0302bf0d4c0afc90f02bf39140afcd8902bf1cac0afc22302bf0e7c0afc82302bf191c0afc27102bf07fc0afc0cf02bf041c0afc1bf0505056e3fe8110825f2d24097cb35025f14ec097c069025f01c4097c203025f0824097c111025f1bdc097c7ff025f24dc097cb4b025f25a4097c2e5025f2264097c3e3025f26f4097c3eb025f170c3ef407180d201c65a48071896e01c6038812f8afa04be2aa8b4a80e32cd4038c0711691044659c811182aa044659a811180d2044659c8111857e0446101830680d301a45a4410b8ce62d2a034c10b00d30444034c12f00d32ccc034c06902b728540adc15b02bf1edc0afcb3502bf25b40afcadb02bf1b3c0afc15f02f305640bcc81502f30b940bcc57d02f3144c249415f8216057e088815f80d2057e599815f942a057e027815f95b6057e367815f95ae057e59a815f92da057e097815f82b6057e1dc815f8c42057e05b815f9696057e2bc815f8fe2057e341815f83ca057e2be815f8af6057e59f815f83ba057e483815f8a26057e400815f8992057e222815f92ee057e474815f8f92057e001815f8d2620e20adc555169504be59a812f857e04be097815b9696056e0aa84d0825f0444097c10b025f01a4097c12f02b72d2c0adc555029b148c2be412f822204be085812f80d2))) (q (ReplayFast.packedGroup 6 0x14dc020c36700832ccc020c4910081011e0f188cc80830d9c020c53700830104023c53b008f011c024c04b0093012402dc6cf15b901265a580498aaa08e2020c041009314ec024c04700932ccc024c04b00931eac024c25500932cc4024cb27009321a4024cb4b00932d0c024c04900b7028c02dc05b01532d04054c29301530e2c054c3e3015312fc3044049969601263b9804983c6012659b80498526225a020c53b0083011c020cb330083012c020c7ab00830954020cb3100830104024c77300931db4024c1e300932cdc024c37100930ad4024c29300930e34024c04901532234054cb4301530f8c5a540418a7601060238041808202a659980a98f5602a612a80a9966202a605180a9815207ae5a081eb860207ae3798b4a8153012c054c0410153011c054c53b01530124054cb430153016c054c29301532d2c054c04901532d0c054c25501532cc4054c0a301532d04054c38b0153151c054c52f015312fc1f140a39666028e50f80a38c7e1e5a02dc04b00b72ccc02dc04700b714dc02dc25500b72cc402dc53b00b70b2402dc2cf00b72d2c02dc1ed00b7016c051c20b014707d4051c3e301471824051ca1f1121012e599804b8082012e023804b8a6e012e12a804b86ce012e172804b85ee012e051804b850e012e164804b966e012e167804b8596012e3b9804b83da012e177804b80b6012e0f5804b8416012e0fd804b83ea012e02580a985da02a62aa80a98c3202a605483eb8a5a0fae29783eb84120fae02483eb89b22d0a054c4911665010602380418466010612480418a6e010612a80418a7a010629d80418ac601064658041886e010617b8041814601061438041969601061f58041964e01065a180418e06010610580418bc2010621680418cb601065998041859201060f18041859e01060f6804183d601060218041808202a63e480a887d710dc1f5c2f707d70b941f5c3eb02a510de29d8437808e10de46584378ac610de249843784161c0a1f5c25507d72cc41f5c6e907d715bc1f5c24907d705641f5c10507d7011c1f5c53d07d72ccc1f5c70307d7078c1f5c3eb086f2d0421bc0cf0821108e3da80c083cf2c942a5404984aa01265988049964e0222023c093008f092c023ce07008f08cc023c249008f14dc023c53d008f108c023c56f008f158c023d00b008f011c024c2f700931ff414040479666011e20780478126011e1f580479e0a011e5a080478f56011e02380498ffa0a02023cb33008f103c023cd99008f36c4023c093008f359c023c193008f0954023cb31008f3404023d01f008f0b94023c0a3008f0a1c023cb37008f0b24023c8f1008f2d2c023c2cf008f1cfc023c1ed008f1a1c023c1e7008f35c4023c177008f0124023c04b008f011c21bcda5086f108421bc459086f384c21bc425086f022421bc815086f24dc21bcb43086f056421bc38b086f032c45e44259cfa10967228425807a109670b84258e22109639984258e7210961fd84258e6a109638c84259696109612a84259662109659b842591e210966808425964e10965928425968610967c68425821610961c58425887a109625b8425896a109619584259afe1096768842581be10966c38425903e10966d08425914a109670784258e1a10963958425873e10963b184259046109639384258446109610b84259c3e109606084258ffe333a211cb3308471eac211c423084b0b94212c2f7084b2d2c212c555084b1864212c425086f2c9c21bc3e51685109612a84259662109604486288847024c211c23308471ff4211c8191695104612a8411966210460ac84118de210465a1841187161302207c7731265102e5f3881487e33b2c44543eb96660fae12a83eb96620fae50f83eb8c7e1d021f1cb3307c708e41f1c89707c7151c1f1c56307c712f41f1c1e307c707d41f1c20907c71e5c1f1c52f07c718fc4484141966e050615881418ca605021e1c71d07872cd41e1c2b507750ebe1f283af8cb60ebe480846c871f2ce41c7c2b50231014650a805086d32d241b4c3d3107d0d4e1cb8353920e149a19ac4b70d5107460c181d086530874368430f8ab215fa163c8a10db90aae77b82ab8dba0aae3a582ab880a0aae36d82ab88520aae7ca82ab887e0aae1558572827f01c409f42c59b420b164878d888577235459941db83c6076a155c743055701c4779429f81d609fa134c3e90fa109960ee826587d20992130cb4904c312dc07942559012013a10bc707042f1c1410bce1f042f101410bc68f0b5907be805810a83a7208c0e9cd71123d06fe5a581bf830a06fe49681bf82f61dda0c3c16d099105763f68b3e82af0b8c5a540b7838202de0998328809f2cd4027c0b7009f2ce4027c2bf009f013c0abcb4302af05740abc8f9169502de5a480b7809e02de5a180b787ca02de05b8157966a055e0ab8187848a061e5a481878af6061e2aa8b4a82af20440abcb3502af02dc0abc04f02af2d0c0abc157030f2d240c3cb7f030f0f940c3c105030f06fc0c3c18703a709a434141bf966a06fe05b81bf96fe06fa0e4c5750393074c2bd40b7966a02de05b81c9809e07265a181c982ae07260f781c883ff059c0ff41ef902207ba0ffc18103ff16fc59741ef966a07be5a481ef8a7a07be5a581ef809e07be5a181ef82ae07be1f281ef820a07be20587c883bf) (q (ReplayFast.packedGroup 6 0x304005c73300170e6c005c00b013b361c04ecda1013b106c04ece13013b1c2c04ec72b013b0e8404ec81f013b031404ec5d9013b178404ec2f7013b1b3c04ece7d013b198404ecad9013b0e7c04ecb27013b287c04eca19013b282404ececb013b0fc404ecf8d013b36cc04ec8df013b0f0404ec09d01b7229406dc90f01b7229c06dce0f01b7085c3bc40c587ca031621680c588b622f2054c04901532d04054c0a9018b287c59940a987ca02a61b380a9809202a65a080a9969602a629d80a985e202a606d80a99cfa02a605480c59ad203166b380c5834a03161b880c58012031646f80c58aaa031632880c581ca031625c80c5967e031643f80c58e8e0dea054c367015314dc054c04901532d04054c1e7015302a4062c4b7018b35fc062c4b5018b158c062d01f018b0954062cb31018b402c062c10b018b0614062c777018b2b64062c6cf018b1594062cf8d018b14f4062c04b018b2d2c062c041018b365c062c24b018b381c062c249018b031408fc511023f178408fcb33023f082408fcb3f023f2cc408fcb41023f2b6408fc63f023f0cbc08fcdb1023f028c08fc069023f391c08fc8311c89036e29b80db84aa036e59880db86ce036e02480db9682036e56c80db8d9e036e4b680db8aca036e5a580db8082036e29e80db8606036e15a80db90ee036e43c80db9666036e05180db8796036e59b80db8c7e036e3b48088818b031459940699a0201a639f80698d0e01a60bb806982f201a670b80699b4a01a66b880699b0e01a66d08069883601a670980698e2201a639980698e7201a645280699c1e01a638680698e5601a61cf806987e201a6768806987f601a623d80698e3201a640f806987ca01a66678069887a01a621680698cb601a606d8069818201a6034811f842e047e00c811f8e4e047e411811f9d8e047e153811f921a047e0ac88bc818b0d9c062c537018b0124062cb41018b079c062c0a9018b12d4062ced1018b2cfc062c4b7018b158c062d01f018b0954062cb31018b25b4062d00b018b042c062cad9018b1b3c062c565018b0f94062c53d018b012c062cf03018b2d2c062c041018b092c062ce07018b18fc062c7ab018b1a24062c35d018b36c4062c0a3018b177c062c471018b10bc062c497018b229c062c0c5023f142408fc5e1023f10cc08fc86f011103166bf80c59f1a031666780c59696031621e80c59b2e031668080c58ace031629580c580360316062811f82b2047e365811f8112047e416811f81ba047e723811f81b60df2062c21b018b196c062c5d3018b1ff442540a987ca02a63288b4a81130d7c044cb310113099c044c6cb01130ccc044c82d011308ec044cb3701130ffc044c11f01132afc044cac101131134044c50701131dfc044c2430d6101263fe804880d31cfc034c68700d305dc034c17900d3385c034cda500d335c4034c0c100d3243c034cd8900d33684034c41b00d3384c034c71100d31ccc034c73900d30fec034c47b00d31c64034c8a500d3383c034c70d00d31cac034c39f00d33b2c034c73b00d30fc4034c46300d31014034c70500d31c9c034c82300d33b1c034c8b700d310fc034c6b500d3244c6bf404b9696012e673804b91e2012e13c804b966e012e219804b8aa6012e144804b852e122a024c25500932cc4024c04900970b94025c2f70097012c034c6f100d32c9c0a9404b8a6e012e12a804b9662012e5a5804b8092012e171804b966e012e478804b85ee012e174804b85ce012e172804b8aaa012e020804b9b2e012e125804b9c0e012e119804b8492012e80f804b8a7a012e29d804b86ce012e5a1804b80d2012e65a804b84fa012e408804b999e012e1f2804b8182012e082804b8206012e0ac804b82c6012e00f804b9666012e3d5804b902a012e592804ba016012e328804b809602266bf80898152022650f808881530954054cd0101532cc4054cb37015323c4054c73f01531a1c054c39b0153049c054cda50153361c054cda10153106c054ce1301531084054cf05015336c4212408982b2022659880898c7e022656c80898d960226416879680d32d2c034cb4300d314f4034c38b00b72d0c02dc3e500b70cac3e440498092016e3d58b32809308cc024cb4b00931554024c27f009314dc024c3670093012402dc30300b72ccc02dc02500b7016c034cb2715ad016e5a5805b8a7a016e5a1805b8716016e1a587c88093012402dc05b00d30e2c5a1405b872e016e5a5805b8aaa016e12a805b9662016e29e805b8de2016e593805b9366016e367805b8916016e22e805b911e2012024c53700930d9c024c04900b712445994049846601265a580498aaa012613f80498a7a0126024805b9686016e1f2805b86561f22025c31303390126024804b8466012e5a5804b8aaa012e140804b84fe012e020804b848a012e124804b84aa012e598804b8a7a012e378804b964e012e044804b9366012e4b6804b8d9e012e25f804b8c12012e245804b818a012e04c804b8452012e154804b904a012e30c804b8bfe012e07784ce809315bc024c4b500932cfc024c23300932d2c024c555009309fc024c53d00930124025cb2700970cac3e44049969601262aa80498466012613f80498a7a012642580498f920126208804993660126367804989260126245804980d2012621682728083) (ReplayFast.packedGroup 6 0x21bc010c86b00432024010c021004f151c013c1ff004f047c5994021804e2d2a00fc537003f095400fcb31003f2cdc00fc041003f2c9400fc0c5003f158c00fce45003f407c00fd00b003f042c00fcb27003f2d0c00fcb4b003f002c00fc53d003f14ec00fc367003f082400fc511003f21bc00fc873003f204400fc7fd003f202400fce7d003f007c010cb4100430084035c06b004f1784013c433004f10b4013c02701b501ae367806b95b201ae50f8b32805b2d0c016cb4b005b01ec016c283005b196c016c7c9005b061c23a402183be0086367802195b2008650f8b32803f12d400fced1003f387c00fce07003f0fec00fc81b003f1c6400fcd01003f2cc400fc8f1003f1cfc00fc687003f12dc00fcd7f003f1bec00fcccf003f036400fc0c1003f0e6c00fcd87003f369c00fc427003f385c00fc70f003f1ccc00fc739003f207c00fc521003f158c00fc56f003f2d0c00fcb4b003f10f400fcf8d003f14dc00fc53d003f14ec00fc367003f0cac00fc05b003f01a400fc0a1003f0ba400fc01f004308f4010c2110043077c010c21300430974010c1050043040c010c70300431b3c010c5c50043082c010c3610043359c010c06b0043365c010c3c90043243c010cda100430084016c6dd005b2b64016c41b005b105c016ce13005b383c016c70b005b1c1c016c72b005b1c9c016c39f005b208c016c939005b287c599401f9696007e29d801f8a7a007e5a1801f8ac6007e290801f80b6007e034801f85d2007e050801f9c3e007e104801f8ade007e680801f9662007e13e801f803e00b6013802d84b200b605d802d817a00b6363802d8c722cba013c1670bbd007e290801f9696007e02d801f9c0e007e478801f8e7e007e343801f896e007e6bf801f8df6007e667801f81b2007e060801f8736007e6c3801f9b4e007e213801f9c2e007e387801f8e66007e39c801f8412007e25a801f9da2007e25c801f9686007e21e801f9f1a007e782801f805a007e057801f820a007e081801f84b2007e035801f80b2007e00f802782ce009e21080278ec2009e45a80279666009e104802791e2009e4e480279436009e6d8802788e2009e00c8026805b1484016cb4b005b016c016c32b005b12d4016ced1005b381c016c3fb005b206c016c719005b207c016c511005b2d0c016c43d005b3e34016c3af005b196c016c361005b01ac016c4c9005b0f24016c02d0127024c0cecd97033b36840cec41b033b384c0cec70b033b1cac0cec39f033b24e40cec823033b1c9c0cec707033b383c0cecdb11149047e2eb82588127082c049c0930e0501a65a5806980d209fa06dc6e504b103165a580c5818a036e2aa8618818b0104062cb27018b0f945a1409d8b422cc2044c7c5103101b633c8752808314dc020c36700832b5c020c04100db2ccc036c7fd004901065a580418112010633080418d9e0106020806d82a601b6172806d8aaa01b6175806d801601b629e806d8a7601b611c806d813a01b625a806d967e01b6139806d91d201b65ee806d82a601b6172806d881601b649f806d80da17ca04ec661013b1b3c04ec041013b054c04ec2e5013b155404ec493013b002c04ec53b013b0274062c40b018b24fc062c941018b1864062c7370153039c13f409d8f562cca044c0410113022404ec40b013b1eac599408980820226044809d85ca054a044c5550113022404ec48b013b1b3c33040898a76022629e80898aaa0226034808984fe022621687c880d308444b9404180822cca024c4c30a59010629b804184aa010659880418de201065a1804182b2010637480418a7a01065a5804186ce01062658041968201061d78041815e01061f28041821222f2005c53700170d9c005c04900172d04005c00b00832d0c020cb270083132c599400b87ca002e0058041967e010625a8041969601062aa861880170124005cb410017002c020c04100d31eac599404184aa010659880418146010613b85de801714dc005c25500172cc4005c00b00831ba4020c04900832d04020c04100d314f4034c36700d301a4044cb330113028c044ca1f011318fc044cad90113099c044c32f01131b3c044c1a101130e1c04440698f562cca025cb3100970a8c025c2d1009719ac4a7400b9696002e1f2800b8016012e2aa86188017002c025c5370097407c025c36700970124025cb410097079c025d00b0097042c025c18500971ddc025c4b7009735fc025c0a90097143c025c56300970e4c025cb3f00970e5c025c53d00970954025cb310097012c034cb4b00d30104034cd9700d3092c034ce0700d30924034cb3700d3391c034c2b500d32ccc034cdb100d339f4034ca1f00d318fc034c56500d32b64034c66700d31f5c034c32f00d33e34034c6cf00d30d74034c87f00d31784034c8df00d1002e054800b8a1e002e2b1800b8016027614d809d8516124a005c24b0017381c005c0410017365c005c53700170954005cd01001714f4005cb310017012c005c73f00171a1c005c36700170124005cb410017079c005c4b7001735fc005c6fb001705e4005ce1700173694005d01f0017402c005c10b001702a4005c50f0017158c005c39300173b44005cb3f0017333c005cb4b001710f4005cf0300170fec005c24900173914005c73500171ff4005ce1f00170364005c70f0017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9961ca826591e2391a0e9ced103a70fec0e9c81b03a71c640e9c6fb03a705e40e9ce1703a71c3c0e9c73303a71ce40e9c81f03a736940e9c45903a7384c0e9c70b03a71cac0e9c39f03a70fc40e9c3c103a70dd40e9c8df03a7074c0f3425d9662097631f86c684772cd411dc253047708ec12ec3670995050e1cb81438716050e4c2814284b3009456b424f935a2cca126c64b1665090e5a082439e0a20ca11ecce9047b219c6734219966a086605782188477094c11dcb9b04b1002e005823b90122cd2116cec9045b3b04116cee3116507160e283f8817f0c8405fc0bf076d08ae5a4822b896e226202fcb4900bf155402fc52700bf017c30c41539dc2054e76f81538d723b0205ccb430173251424d400b8ffa002a033c40d0b71002e5a4800b8172002e5a1800b964e002e404800b82a6002e172800b9692002e05c800b9686002e12a800b9662002e378800b8016019e11480679696019e2aa80678afa019e2bd806787da019e132806780be019e37080678ff2019e222806790ae019e24580678a12019e0b6806782ea019e0a2806786da019e042806682a72d240a9c0b902a72d0c0a9c14902a709540a9cb3102a71bc40a9414990e6052643881499012052659a8149902205263fe81499692052605c8149801605260a4822b85ee08ae114822b966608ae2eb814484532d24114c3d31079052659a814996920526005814984520526115814985f605261828149966605262eb814982920512115cb4904572cd4115c00b045708ac116c48d045b0244116c22d047715545a5422d969208b6005822d816608b659f822d968608b62be822d8af608b6381822d87da08b6132822d80be08b624d822d968208b6218822d89da2d2a115c5d7166508a659a8229969208a6005822984a208a62eb8b32843b195459b420b904e1e6a0ffc7cb06c107d659b81f591e207d64e481c283db07d40f641fb89ce1cb2017c02f006907d625b8b4883e7107c1b041ed8d522d220f5c21504ad079e59f81e79da2079e45384aa83bf1cfc0efc68703bf1bec0efcda503bf11640efcd7103bf361c0efcda103bf22940efce1503bf1c340efce1103bf10140efc0d9058d070e72281c38e7e070e34381c38df6070e0bc81c39b4a070e22c81c39c32070e6b881c39b0e070e6d081c3914a070e70a81c38e22070e39981c38e72070e3c481c38e6a070e38c81c39c1e070e38681c38e56070e1cf81c39d96070e39d81c387e2070e70f81c381b2070e11181c381820e720c3c361030f03240c341a19086068659981a1892e067637e819d867a0f5a0c3c21d063d05ae116810a82c71674148411f86ce047e2d183b2821b10fc086c46b11ad011e207804681b72cc406dc4030d9503162aa857c8173002c05cc4d5169502865b1848c81270f9428e407b8c3e01ee307876e80d7114c599405b88922cc2024c0b900930424024c36b0093101c0b540418dca01061b08041843a094a00fc2bd0c9d002e00f800b841e002e024800b803e002e020800b964e002e5a1800b9696002e005805b8a7a016e3fe805b9012016e12c805b85c6016e2aa805b815e016e115805b8cb6016e2c9848a8093007c024cb4b0093002c024c53d009314ec024c24f00930934024c7fd00930b8c024c555009317cc024c0f1045500b62dd852e8043059c010c0bb0fd5007e00f8021818a00862b180218a6e00860208021964a00865938021968600865a580218a7a008629d802186ce0086010802d842200b60ef802d8e0600b62a3802d8d9e00b60f9802d966600b6295802d871600b64c28ad8804300b4010c53700430104010cb2500432c9c010cb4300430e2c010cb4100430314010c50f00431464010c0210093007c024cb4b009314f4024c36700931ff4024c07b0093196c024c04900b71b3c02dcad900b7287c599402d804200b6020802d818a00b62b7802d969600b6593802d801600b629e802d8a7600b602d802d968200b63fe802d901200b603d802d850600b6016806b898201ae2a3806b81c601ae0ff825880b7008402dc04100b72d2c02dcb2700b714f402dc7fd00b7016c1414021803e008629b802184aa008668080219662008659b802191e2008639f80218d0e00860208021964a00860628021896e00866bf80218df6008625a80219da2008659f8021894e00862b180218ade00867228021a03e00868058021830a00863bb8021964e00865a180219696008621e80219fc200867c680218016008629e80218a760086010806b968201ae782806b871601ae195806b81be01ae599806b939201ae3e4806b82f201ae6d2806b80d6024e3c480939ad2024e43980939022024e3fe80939012024e6b880939cfa024e66780939c3e024e13f80939c0e024e6c380938182024e40d809385ce024e17480939c2e024e6d08093921e024e38c80938e1e024e20d80938dba024e39980939c26024e20b80938e72024e38580939c1e024e40f80938e56024e3838093873e024e39380939046024e0e18093821a024e04680938346024e12c80938842024e372809382c60f2a035c1ad00d70694035c4df0acd008629b802186ce0086010806b8d9e01ae56c806b943e2cca010c04100430314010c5630043002c010c53b0041009e5978027817a1c8a010c25500432cc4010cb2700432d0c010cb4b0043) (ReplayFast.packedGroup 6 0x4e276801389fe004e0b280139f16004e0b0801382b2004e30180138162004e11c801385d6004e067801386fa004e075801381da004e07180138d5a004e3d880138456004e4948013999e004e6bf80138742004e5998013809e004e0d280138aaa004e0728013873a004e59a80139236004e5978013802602de26780b7806a02de09980b6874302341d0c09101110e76148839d856e0e76186839d9cfe0e7648a839d84960e762d5839d91d60e766d8839d9c0e07d21bec0e906fb03bc1bec92906110dee027837b8dbe0a421b5c2f906d717242584357858209621aac1810081043e148810f810a043e31f810e83a3080c0e841e9887a07a60f48b42869722941a5c417069736cc1a5c9c90db90d1e109848c867f0b04188433d8f920baa188c165059d07ce2dc81f380ce07ca172c04f05cb2d0c172c90306210b0e0b282ce857f013c15fc291057f02ec15fc6e5057f1abc36442b7809e3402148c04f166100c60e3803084ab015c081423786aa01720e2c979166506de16982ce82ab02ec0aacbd1020904f6027813d966204f615a813d966604f64ab85de809f0954027cb39009f08dc027c155009f2ccc027c1b7009f0cfc027c04f027b2d2409ecb4b027b0b7409ec347027b0b9409ec2cf027b0fcc09ec2ed027b0cf409ec203027b184409ecad9027b0adc09ec953027b169409ec6cf027b2cdc09ec69b027b083409ec7b9027b1f8409ec7fb027b155409ec0bb027b1b1409ec493027b039409ec929027b04f40e2c0b5038b13b40e2cb3f038b04740e2c7c9038b1a9c0e2c361038b1f340e2c2eb038b1f2c0e2c007079d02de05b81c58382071211bc80d009d06ae6b481ab8356359a117cdb108b106de12a81b7967206de0db822f969608be0aa88f8836f2d240dbc1b7045f12e4117c60d169506de5a481b786d606de1f281b784aa06de59c81b78f8a06de0db822f969208be1f4836a836f09540dbce7f036f2ce40dbc2b7036f39140dbc2bf036f38140dbcdb1036f2cdc0dbcb33036f27240dbc03d036f385c0dbc04f036f29640dbcb49036f2e340dbc2ed036f169c0dbc613036f1e1c0dbc33f036f254c0dbc69b036f1fec0dbce1f036f1c3c0dbc733036f1ce40dbc3fb036f1cd40dbc719036f17c40dbc2bd036f35fc0dbc3ad036f36940dbc459036f384c0dbc70b036f1cac0dbc39f036f3b2c0dbc73b036f0fc40dbc3c1036f1d940dbc611036f08dc0dbcf8b036f2d0c0dbc36b036f0b0c0dbc34b036f402c0dbcb3f036f3b440dbc80d036f229c0dbcccf036f3b140dbc0d9036f0a440dbcedf036f35c40dbcefd036f361c0dbc223036f208c0dbcec1036f3b6c0dbc22f036f183c0dbc61b036f22e40dbc1b706af0d5c1bdc55516950d5e12a835796720d5e1618357a03e0d5e805835786ce0d5e0a6810a845f0f74117d01f045f1d84117c3c7045f0d5c117c22f06f717dc1bdcb4106f73c141bdcb4b06f715541bdc19b06f70d34353436b86ce0dae3d88b4a86970d9c1a5c1dd06971ec45a5434796720d1e16e85a6867f2d2419fc255067f2ce419fc04f067f2ccc19fc7fb00490cf6309804e8677163419dc4e700cd0cae59a832b856a0cae327832b96c604ba18fcb39063f0b54186431388b20c4e20d83139b660c4e4e48da0860b208c47343038dca2312180cd8906031a3c48742fb8c4a08ca17bc5550f3d0bc63de823285df0e9c177c3430a3d0bb610482ed8f560c22119c92116690836599820d8e2e0832086c03d021b1cfc086c687021b0304086c39b021b049c086cda5021b1164086ce19021b0efc086cd89021b3684086c8a5021b3854086c711021b1ccc086c739021b1e24086c735021b1c64086c6dd021b1014086ce11021b1c34086c72b021b0e7c086cecb021b1cec086c3f1021b086c086c10d01870efc061c6dd01871014061c42901871ad4061c68f1c3d01a6176806985de01a63e48069968601a61f28069969601a60a4806985ba01a61858069966601a61f98069966201a62aa8069818601a645e8069900601a642580698abe01a6034823386c208ce11982f1895e0b2a177cb4b12290bb65a182ed82ca0bb61f282ed96960bb64ea8840818f031c176c10905db02bc45e42658756099648782658dba0996202826588520992175c27b05d71e1413f42e996920ba62be82e98aaa2d2a173c7c506150b9616182e585ba0c2a167c14906150b2e1e982cb8aa615fa164c3210593107c1a342c780320d82162cab5102506966b381a5834a35a215ec33b057b0cfc46f41539d8e054a035c06b16650abe3f88b48822b0a8408a42ab8d9e2b72151cb37054716541ff429b87e20aba0a2c145169101060208b34830f061c59a40c5818a2d22028c0511665007e00f8b34852f19445a44077881a01da149c4b3168502d606e80b485231afc48b4115854a04520bbc68f02ed0a2e127828b86a20aaa08ac115051708f459842899df21212143c70b050f1c34143ce1f050f383c143c68f050f0b14452428383ca0a0e2bd8283967e0a0e1f3865e84370e6c10dc501042d06465e4876082872ce40a1c2dd0619030e5a180c3817a030e05780c387ca030e0618143965e050e32d81438322050e10d814382862cfa0c8c3df032109f670f827d81b209f6214827d877e19fa08fc11f023109de03a875680d7286c0354265887e)) (q (ReplayFast.packedGroup 6 0x9be2ae826f893e09be1b1826f84ce09be135826f84de15863c885618f1a158646885618e2a1f322aec00b0abb2ce42aec9770c0515365a4854d8016153659c854d855615361f2854d8a92153617984fa8a970fe42a5c71f0a9711842a5c82d0f3515260058549967215260b282e68a8b2b5c2a2c00b0a8b2ce4012453f942a2b5a192c209064b00841d34317864a0c5a0b5c42102d5024e0498b4281b7101c06d41a19666068620381a08a73002c59c434b8e560d2e237834b9c8e0d2e383834b8696383a298cccf021914b6203822a846f2cfc11bc7d9046f08dc3ed45278972149e2be85279692149e2aa8b4a8a4b11245a0451986c2146606488c2875705640db411b8756046e060811b8236003a170c20105c30b84184451386d2103a148c29116710c1639383059da60c12287cf7b0a1f3de4287c445169507a60f48b4a82d705ac5a5443588c210d6199843483f307e4249412382462d321a5c6d70695143602a86568a0b10a4282c02b0a09009e38f80268a130214284c3f90a13101c284cb2f0a132d04284c38b0c0906b63a681ac8a0f141c35843bf877e14266d885099666142636b8509914a142670785098e0e14263938509904614267638509916e142621f85098852142620285098dba14261ea8509857a2152282c4e10cfd140e5a08503880e140e50f87d68a03035c280c7c90a0318b4280c3dd0a03107c292425587d2095227dcb4b09f7155449444f9966613e638e8448858f0b1c08644f795562b7225dc73d09771d1425dc4bb0ad5113630b844c88632d2c218c58506310b261c5843084b72cdc12dc5d704b70b2412dc25b09ef124427bc18b09ef06042d8432996960ca65a183298c060ca63d8832992ee0ca60ee87f883ef15f40fbc06503ef14bc0fbc36103ef03240fbc32903ed13ce16e82ce86030fe459740a1842a028215bc2b5056f121c59a4291856a17b2132c2b704cb0994148410d856e0432061c2b70185097615b8300809f013c12e421b856e086a035c06b05210a1e15b828689e3013c12e427d856e09f2277c867052107ee0fd829080db01b4148404b809e012a02dc04f00b5028e051829081b7013c06d409d809e02720efc2b703bd138e027894e83eb0adc0fac1f50521070e15b81c2843b0874148423d847a0a4210bc2b7042d138615b890e87370adc1cd44dd856e1a1a26cc7930521134615b86d88733013c1cc44c9809e1e2a261c4e305211306027875c88a3013c22844bd8a1a0a42259c04f138d12c64b5829084f309e414844a5809e23f2250c04f11a5127e027894e893b013c36343f587ea0a4224dc8f10521126602787dc892b013c4914267809e099a248c69f0521121e252829088e311c41484481809e190a21ac435052111fe0278858825b0adc0964475856e1ad21eac2b707a90efe15b83be88db0adc3694463856e118a1cac2b70729105615b841488d311c4148440388060a42094c1290521119e324829088c3013c2ff445f89320a4222ec5d50521116e02785e688a71794148444d8b9e0a42224c5df052110e602784fa886f15741484433809e1582217c531052110b6027854c884b18cc148441b8c5e0a4220bc04f0d99104634c8290881f013c364440b8dde0a42203c63f05210ffe31c829087f318dc14843f38cea0a421f6c67d05210fae371829087cf1bac14843e38de20a421efc6c105210f5e5e78290879f19bc14843cb8cf20a421e4c67105210ede33b829087671a9414843af8d420a421d0c69705210e7635d829086fb1af414843698d460a4217dc69d052108ae02786ca83d7013c36341c780ba1b9a0ddc75903771d441d3419583d62cd2076c29101db05644db40b7809e246a03cc04f0b6900d614880358aaa00d616e8035895e00d65938035964600d62e5803586d200d62be803591ea00d62f4803586ce00d62998035838e00d60dd8035838200d659a8035832a00d603c80358a5a00d6184803589fa00d627f803582c200d60a7803581d600d607d803584f600d601a80ec80f30a4403cc19500f3155403cc2dd00f3082403cc61300f3177c03ccb3300f3009403ccad900f311c403cc5a500f31b3c03ccb2f00f300cc03cc60300f3124c03cc0b700f3145403cc27f00f31f0403c41958aaa06562578195832a08ae2be822b8a7608ae3fd8b34832b15540cac2dd032b12bc0cac1950457039c14b41958176065625781958afa03b61b380ed8a7603b617d8b34816f12bc05bc0ed016f2d2c05bc0b7032b039c14b40ed969603b625780ed81de0a5a05bcb4b016f12bc05bc555016f02dc076c3670af902de5a580b78aaa02de16e80b78c0602de05b80ed804a2cca05bc4af016f004c05bc0b701db033c076c19501db03b45a14195832a08ae29c865a81db0a44076c56501db0c24076c57d01db17a4076c20901db2cd4076c47101db184c076c987006102de08380b78bd21e8a009c29100272b5c009c6cf0027180c009c7c500272d2c009c5550027124c009c0b10027407c009c16500270584009c14f00272d0c009c56500272c8c009d00b002713fc009c10b0027004c05bc5e9016f172c05bc4af016f2cd405bc0f5016f03ec05bc0eb016f15f405bc27b016f189405bc1c7016f070405bc233006b19dc01ac031006b1adc01a40139696004e2aa80138d9e004e3e280138926) (q (ReplayFast.packedGroup 6 0x97659c825d85720c7a0bbc03d02ef385c0bbc3fb02ef1cfc0bbc4dd02ef05dc12ecda504bb116412ece1304bb1c4412ec47b04bb1c6412ec73304bb1ce412ec18904bb0fc412ec3c104bb35c412ec02b04bb097422acda108ab229422ace0f08ab1a2c22ac8a308ab118c22ac4ab08ab101443244479c0e111e3f38e0480bf017c222c08315b10ece59b83b38ee20ece55485f48753101c115438f96960e3e1c783a980160ea60b288f8871f092c1c7c641071f1ec45a543658b9a0a4a1accd871b4d0d5e44f8402863b126c18ec73f063b137418ec0d9063b333c18ec0c1063b0e6c18ece45063b272418ece05063b1c9c18ec21b063b35fc18ec0e1063b138418ecd89063b214c18ece1f04450c1650b831c85e70e7440742cd81760b365e880fe85570824155c7ab094507e61bc81f9889e07e622a81f989d207e60fe81f884ef140413bc3e504ef0594311426984ee0966262828483131cec0c4c81f03131ae4764416b85ba0b0a09fcb39027f059432640639666018e09f806380c605ae5a4825880c7017c031c7fb1669017e56b805f827e017e5a4805f80c6017e25f805f942a017e265805f9682017e02f816b968605ae1c5816b8a5605ae005816b82ca05ae1f2816b937e2d2a02fcb4b00bf002c02fc13f00bf018c02fc05f02d71f140b5c1650611017e50d805f827e017e5a4805f8016017e031805f8522017e59b805f804a017e27b805f8556017e265805f9682017e25f805f942a017e0c4805f967e017e3e2805f8aaa017e301805f81da017e2f4805f8472017e139805f80be05ae108816b92ee05ae222816b888e05ae25c816b896e05ae24a816b965e05ae0c0816b819205ae0b58269827609a622d82698a7a094a0b5c27302d725dc0b5c49502d72cbc0b5c98102d725ec0b5cb3702d70e0c0b5c94502d723a40b5c7df02d7033c0b5c01702d724240b5c92b02d7133c0b5c3b302d701640b5c61f02d71fd40b5c7f30f4d04fe0058b3880c7018c09fcb35027f2d2409fc539027f2b5c09fc7fb0049018e56b806380c604fe155813f969204fe005813f967204fe17f813f823204fe401802480c72d24031c00b00c72ce4031c063027f200c09fc35705cd018e16680639692018e00580639672018e29f80639b62018e10180639afe018e134806386b2018e56b80639436018e46f8063875a018e42d80638f12018e15580638706018e1008063840e018e73f8063a016018e26580639e0a018e5a08063a03e018e66780638232018e1c7806385e6018e1ab8063966e018e72280639696018e0c280638216018e031813f893604fe4e4813f8eee04fe26e813f9b4a04fe0ef813f9ae204fe22c813f8e5604fe6c3813f9c3204fe1cf813f9b4204fe39a813f914a04fe38c813f9c2a04fe388813f8e6604fe39c813f87e204fe765813f8e7604fe1e0813f8ff604fe703813f81b204fe27d813f8f7204fe301813f8aaa04fe060813f87a604fe1f4813f87ca04fe29d813f847204fe10d813f967e04fe768813f9f1604fe1c0813f8e4e04fe036813f911a04fe411813f965e04fe453813f83ce04fe0a9813f84e204fe760813f9ef604fe056813f9db604fe225813f809a05aa096c1df025b1cac096c39f025b054c096c8eb025b0364096c019025b0e54096c12d027d0b365a482cd80160b3659c806884df2ce4137c2b50ef909a65a48269801609a659c8269855609a6134826f87ca09be2a4826f85e613ea134cb4904d3002c134cb3904d314fc134cdb104d3080c134cd7f04d30d64134cad704d3286c134c8df04d30eb4134c85b04d31e24134c2ab04d32b74134c26f04d30564134ce7f04d3402c134c20904d3132c134cb4104d3407c134cb4304d33e2c134c3e704d3333c134c11904d30e3c134c2f304d30d5c134cb3704d33914134cb4b04d30614134c10b04d3018c134c49b04d32724134c4f704d31ddc134c4dd04d3077c134cda504d30364134c72b04d31164134c4d104d30304134c39f04d33864134c8a504d31cd4134ce1504d31c64134c71104d31ccc134c73904d30fc4134cecb04d31cec134c3c104d30ea4134c269059b2cbc166c3f9059b17e4166c79b059b1294166c82d059b0b44166c795059b103c166c1e9059b3b14166c0bb059b0edc166c5c1059b381c166c8d1059b086c166c9ed060909a650d826980c609a626e8269895209a65a582699afe09a600582699cfe09a61668269867209a605e826984d20d963fd83659c0e0d9610d83658e4e0d96411836586ca15164468545870215162aa823886cb27b41b2c1e706cb1d841b2c92d06cb0f741b243a996920ea600583a99cfe0ea666783a983be0ea639583a9873e0ea606083a98e3e0ea638e83a98752151659785459c0e151605e854584d2151610d85458e4e1516411854583ce151648a892c84df2d24137c00b04df2ce4137c2ab04df09bc2a2c2ff0a8b04642a2c8030a8909be2a6826f968609be5a4826f801609be59c826f855609be2ae826f966e09be1378561969615860ee856187ba15863fc85618276180a2aec00b0abb2ce42aec2b50ef909be2a6826f968609be5a4826f801609be59c826f840609be1ac826f95ae09be50d826f855609be56e826f841209be265826f968209be27b826f8a9609be012826f965e09be254826f867209be2ee826f84e6) (ReplayFast.packedGroup 6 0x2d2a0adcb4902b700440adc36902b7002c0adcb3702b70ae40adc2d302b70c340adc20902b7056c15fc4f904bf2cd412fc5370655056e1b4815b966e056e15c815b85a6056e152815b8542056e277815b82b6097e0ac825f800a097e597825f816e097e59a825f841e097e29b825f8daa097e159825f9276097e246825f811e097e381825f8dca097e07a830e82b72cdc0adc2b902b70b4c1674011880e0046008815b9686056e0ad825f966a097e115825f82b2097e1f1823b967208ee203823b943e08ee308823b861208ee16e8b4a839f35fc10d40e19b0e03866c480e19afe038607084e0833b002c0cecb39033b0b040cec2a1033b0a940cec20f033b2cdc0cec0db033b05640cec1111695056e008815b814e056e005815b9672056e160815b8542056e152815b82b6067606d819d82b206760888b4a82b700440adc0a702b7002c0adcb3902b70b040adc40702b72cdc0adc15b033b0564115415b9672056e169830a820308ac080c1590615029e5a180a7880e029e1d480a78992029e21c80a782b2029e1f180a78176029e59c80a7814e0406080815b966e056e169815b856a0c2a080ca1f0203101c080c15b02030d9c080c7e702032d2c080c25302030b74080c16702030bb41d340a7800a029e10980a79692029e5a580a7816a025648a83608023002c008401d880e0076152801d8542007625480da8023004400ec407003b103c00ecf03003b211c00ece7f003b2ce400ecb35003b059400ec26f003b391400ece07003b0fec00ecdb1003b2cdc00ec9c9003b00f400ece17003b1cd400ec719003b045400ec73f003b137400ec0d9003b0a9400ec2d7003b0a8400ec0db003b0f5c00ecccf003b030400ec39b003b049c00ecda5003b116400ece13003b1c4400ec733003b1ce400ec189003b208400ec1e9003b001400ec287003b007404ac72b012b2f5c04ac71f012b0e7c04ac1a1012b2cbc04ac3f1012b143404ac3e1012b3bec04acd7f012b2cfc04aced1012b1d3c04ac21b012b229c04ac727012b3b1404ac823012b3b7c1f7401d9e060076423801d9cfe007659c801d966a00760b2801d84de0076722801d9c0e00761fd801d9b62007659b801d9392007601e801d9c2e007639a801d8e32007608a801d8e7e007626e801d81b20076152801d85ae0076150801d81b600761eb801d999e0076060801d87360076093801d9b4a007622c801d9c260076388801d8e66007639c801d83120076410801d800a0076080801d880e007615f801d83d20076143801d8e5600761cf801d87e2007677d801d8e9e007600e8095814e025659f8095812a06761f0819d9afe067610d819d8e4e0676411819d82a606763b1819d9dee06767c6819d8e9606764d4819d89ae06762cb819d9f2e06763ba819d8e860676779819d80e2067621f819d818606762cc819d8bde140a053ce7f014f2ce4053cb35014f0594053c26f014f3914053cdb1014f2cdc053c9c9014f381c053c115014f1cfc053c4dd014f0e6c053c127014f3694053c459014f384c053c287014f1cac053c39f014f0fec053c03d014f385c053c735014f1c64053c711014f1ccc053c739014f0624053c2a1014f0b5c053cf03014f211c053c1e9014f029c0cecf8d033b1d8c0cec823033b1c9c0cec21b033b35fc0cec1cf033b04fc5a5401d9e060076423801d9cfe007659c801d966a00760b2801d84de0076722801d9c0e00766d8801d966e00764e4801d807a007670b801d822a007639f801d89ba007606c801d999e0076060801d87360076093801d9b4a007622c801d9c260076388801d8e66007639c801d850e0076395801d873e00761f8801d9df600763a7801d87f6007639a801d8e3200760c4801d90420076002801d82020076150801d880e0076152801d85ae007615f801d81b600760f4801d965e0076286801d87c200766bf801d967e0076768801d84360076393801d904600760a9801d8ec6007677b801d9f1a00763a5801d9356007626b801d8b2e00767cb801d8eea00763a1801d9de60076038801d9db6007621f801d9d820076061801d914e007600c801d8ef600760ce801d879a007600e823b85da08ee082823b84be08ea008c407002308ac008c40f00230564008c0bb00232f44008c3b700232cbc008c71d00231904008c0ff0023015c008cb3f00233b44008c00b00232ce4008ce7f00230e3c008c1c50023004459b41c5836e0716155813c80233c0c008c847002336c4008c11500231cfc008c4dd00230564008c00500232cbc008c50d002335fc008c6fb0023216c008cccf00230364008c0c100230e6c008cd870023369c008c45900233864008ce050023384c008c71100232724008c287002311e4008c7390023086c008c46f00230e7c008c3f100233bec008c74f00231e24008c47b00231c64008c18900230f04008c407002316f4008c2d700230a84008c1e900233914008c31d0023208c008c15300231d8c008cef700233e34008c74b0023102c008c3eb0023135c008c59700233e5c008c77500231d0c008cef3002301c4008cedb002310fc008cec10023030c008ceb900233adc008c8a700231dac008c77b00232274008c8a900230674008c1c500231ea4008ca1d00230044265c5eb06e912a61eb840e88c714dc5a4445580160c3218fc1dd0ae9)))) (q (q (ReplayFast.packedGroup 6 0x2760ac809d85da027627c809d838a027659a809d966e02761b480a680f3287c03cc2a500f30a8403cc0db00f313c403cc52d00f32cdc03cc33300f30ad403cc12715b1016e010805b8582016e38e8b348043008402dc71d166900862038021809e008602d80218756008659b802186d2008602b8021814e00860ce802080b70a9402dc2a100b7036c02dcb3700b7083c02dc0210731015e1b4840e809f002c027cb39009f2ccc027c407009f013c02bc05700b72cdc02dc09d00b7056402dc05b00f30b0403ccb3500f313e403cc20900f319345a5405b82b2016e48e8b4a80af0b4c02bc2b90585013e599804f943e013e005804f9672013e027805786d2015e1998057966e015e56c805785a6015e1b3805780b6015e02b807989e201e60ac81c480af0f2402bcbd100af0cac597404f9666013e005804f9672013e203804f8456013e207804f87ae013e02d87c4803b015c00ec3d110890006000801d8016007659c801d85ba2d2a008c3b90023055c59b40018022000600e80018002013e027807980b601e60058b3880b7002c02dc60700b7059402dc2a100b70b5c02dc30900b7082402dcb3300b7112402dc40700b7016c03cc1c500f313e403cc72100f32cdc03cc37f00f3144c03cc16307f9016e10486f4809f0a94027cb43009f013c02dcb3700b704f402dcb2f00b701e402dcb3900b7055402dc05b04b7117412dc0ed04b7082415b405b88a2016e02d825b966a096e05d825b886a096e15a825b95b208c61b3812e80f30ffc03ccb4300f30a9403ccb2700f30f8c03cc07904631184118c43504630cb4118c30f0e3504f609e823180162ce209ec04f027b2cdc09ecb43027b08c409ec45d027b03b409ec209027908c60278231966e08c60aa8231968608c612d823184620a3e599828f880e0a3e1d4828f86660a3e56c828f86ce0a3e308832a84b72ccc12dc71b04b70ccc1d44231809e08c659b823182aa08c615282318b5608c659a8231966608c62038231875208c65a4823186f608c6199823195b208c65a5823188ca08c60ee823192960ce20aaca1f1665013e5a1804f86d2013e027815581da055610481558c0e05565998155889205561bf8155814e055626481278fd22cd2027c2a5009f0a84027c0db16650006000804f80162ce2000c01d00030044000c00500032d24000c33100030004027c2c3009f09dc027c2b9063900061988001969200060058001802200061508001968600060aa8001966e000615c8001861a000622e80018412000610180018002013e3ad804f9666013e107804f8776013e203804f816e013e296804f885a013e597804f8566013e12d804f874e013e1c6804f915a013e50e86f880030554000cb3700030ae4000cb4300031174000c12700030004027c0bb009f013c59941279686049e0aa8127966e049e15c812788ba049e1988127965e049e1db805a80030554000cb3700033814000c2b900032d0c000c45d00030004093c04f166500065a18001803a00065a48001800a000600880018a02000612a8001967e00060aa8001966e000615c8001801600063be800182c200060a7800188ba000618680018662000608a80018e7e000626e8001999e000606c8001818200061cd800181c2000659980019686000647f80018016000673f80019c8e000608a80018e7e000626e8001999e000606080018736000609380019b4e000621380018f12000611780019c32000639a80018e32000670980018e22000639980018e7200060c48001841200067c58001854a000620380018a5a00061bd800188220006403800183ba0006081800180b2000631a80018e3a00062038001876e00066bf80018412000608a80018182000616b8001854200060f48001915a00061d3800186b6000650e80018ff6000646f80019c3e00062708001840200063858001869600061cf800187e200061df80018ed600060078001851e000600082318f9a08c6118876082ab3e2c0aacb4302ab00740aac33102ab2d240aac00b02ab39fc0aac0d902ab333c0aac01102ab0a940aac2d702ab0a840aac1e902ab04540aac00502ab0da40aac2bf02ab2cbc0aac50102ab0cfc0aac2c102ab38140aacb3302ab36c40aac40702ab036c0aac9c902ab103c0aac1b502ab02ec0aac155079b02d41e6c437079b0f741e6c361079b01541e6c019079b35fc1e6c10d079b0ae4722433f96860cfe152833f85420cfe22e833f81b62cca198cb4906630014198c2a106630a94198cb3506630cfc198c2c1066314dc198cb4306631174198c22906631b94198c12f06632cdc198c0db16650c76597831d857e2cda187c8dd1009045e08b830f8666029a00ec30f003b2cd400ecb33003b007418ecb37063b083c18ec00b063b2ce418ec2b5063b09bc18ec5ab063b056418ec607063900761b4801c863b101c18ecb35063b0c941cc430f861e0c761b4831d803a2cca187cbd1061f002c187cb33061f013c187c159061f101c187cb39061f2cdc187ca1f061f1844251401180222cca15fc369057f0ffc15fc3b7081d004600882bf80162ce20adc00b02b70ae40adc20f02b709bc0adc5ab02b705640adc32503d50046008815b8662056e199815b880e056e0ad82bf943e0afe34482bf95b20afe59f82bf86ce0afe5a482bf896a0afe2be82bf8aaa) (q (ReplayFast.packedGroup 6 0x17659c805d9666017603c805d9556017602f805d86ce017607c805d80ae0176129805d86d2017602e806b88c201ae597806b831601ae2a7806b969201ae000806b968201ae4cc806b86e201ae26f806b80d602b67c580ad81b602b65a580ad966a02b600580ad967202b659980ad80f202b655580ad80be02b61b380ad969202b600080ad8aaa02b63d881f880d70004035cb3500d7045c035c0b500d7084c035c00b00d72ce4035cb3300d701e4035caab00d7017c035c36700d703e4035c05700d7094c035c36900d70174035c46100d72cbc035c18b00d7153c035cb4900d72664035c37100d73f84035d00b00d739fc035c04700d70ad4035ce4500d7381c035cdb100d72724035c03d00d7385c035c11500d71cfc035c4dd00d7060c035cd7f00d71bec035c01900d700ac035c39b00d70384035cda700d70c4c035ce1300d71c44035c73300d71ce4035c28700d71cac035c39f00d7073c035c72700d7208c035c3fb00d71cd4035c71900d70624035c16700d7407c035c2d700d70a84035c1e900d7090c035c19700d71554035c2dd00d71d9c035c1e500d70bb4035cb3f00d71f2c035c8d11095015e00280578176015e06480578602015a02ec00b00bb2ccc02ecb3900bb0174035c2ed00d70b745a5405d966a0176005805d967201765a4805d80d2017659a805d8016017673f805d9c0e01766d8805d966601764e4805d807a017670b805d87f6017659c805d822e017605a805d8426017603c805d86d20176555805d80be01761b3805d808e017615a805d9c8a017639a805d8e32017608a805d8e7e017626e805d84a6017602e806b965e01ae0c1806b9afe01ae37d806b803201ae015806b873601ae070806b9b4e01ae189806b9c2601ae388806b8e6601ae39c806b831201ae143806b8e5601ae1cf806b87e201ae1e0806b839e01ae393806b904601ae763806b831601ae2a7806b82ce01ae002806b81be01ae80f806b969201ae000806b9e0a01ae16b806b854201ae0f4806b8e5e01ae1f3806b9fc201ae667806b818e01ae056806b833e01ae061806b87ca01ae02c806b887e01ae7c5806b83c201ae805806b802201ae1d1806b95b601ae293806b8eee01ae50d806b8ec201ae468806b82fa01ae2fd806b916a206202ecb3500bb045c02ec0b500bb084c02ec00b00bb2ce402ecb3300bb01e402ecaab00bb017c02ec36700bb094c02ec16700bb2d2402ec00500bb0fe402ec05700bb0f2402ec0c700bb1f2402ec1dd00bb0f9402ec3e900bb041c02ecb4300bb2cfc02ec05900bb0fac02ec40b00bb049c02ec06b00bb1e6c02ec3a700bb0d6c02ec76900bb0174094c7cd02530574094c1cb025323ec30f41278016049e59c81279666049e176812785ba2d2a08bcb35022f2d2c48a41119672044659a8111856a04461378111825e04460ac8111817607aa06dc2dd169502d600580b5967202d600280b586c202d605a80db965e036e06d811185ba2d2a05acb35016b2ccc05ac00b016b2ce405ac079016b0fe405ac0b502232cdc088c2b5022306dc088c15902231184088c1eb02230ccc088c0bb022308c402f40db9692036e2ac80db80f2036e59a80db8016036e59c80db9666036e06d8111966e044615a8111841e0446195811186ce044629d811180be044636781118562044630581118c06044618c81118242096205ac369016b2d2405ac057016b08ac05ac0bb016b056405ac3d70169036e59a80db8016036e59c80db9666036e03c80db9556036e02f80db86ce08a203ccb3500f32ccc03cc07901b72cdc06dc36901b72d2406dc53701b7002c06dcb3901b70b0406dc00501b7011c06dc21301b7084406dcb4b01b7027406dc55501b70b2c0b4409d895e0276253809d86e202765a5809d8aaa027616e873080f32d2403ccb3500f314dc03cc00b00f32ce403cc2c100f32ccc03cc25f00f306dc03cc12f00f32cbc03cc15900f302ec03cc3f903d5013e005804f92a62ce2023cb35008f1234023c257008f02ec023cb63008f0c04207402187f2015a000c0011665004680f809c80030004008c00b167100060088001966a00060008021858200860278021875600861cc8021854a008615080218022008659a8021800200861608021809e00861d5802181b60086107802180f200860108047880e011e05d8047891a011e2a180478a82011e0888047843a011e1928047915a011e50e80468223101c088c01102232cd4088c00102230b04088c04f02230eac115404f8022013e59a804f8002013e160804f8016013e152804f8542013e59b804f81b6013e0ac804f82222d2a000c04f00032d0c000c001022f407c08bc117013b2c8c0f74079802201e659a8079809e01e65a18079854201e61528079858201e60538079825201e2008c011013b049c04ec09d1695049e0108127880e049e50f812784120e9a053c00b014f0b4c053c2b906190276005809d809e02765a1809d85420276152809d85ba027612e809d81da01e606d8b368023013c008cb4300230004008d01f0023402c008c01100f32c8c0854011809e00465a18011943e004680580119692004680f8011880e0046000801180c600460088079969601e6085807986ce01e62aa807985ca016e0a680ec8043008402dc2dd16950086010805b809e016e02d807980f2) (ReplayFast.packedGroup 6 0x18b4003c107000f0154003c00b000f2ce4003c71d000f2344003c761000f015c003c2b9000f2d24003c047000f004c003c369000f0084003cb2f000f0014003c001000f2d04003c501000f2d2c003c2dd000f1554003c6a7000f12ec003c2f7000f001c02ec3c700bb131c1624007800e06b202bc00b00af2ce402bc4f3169500861db8020808b107c05f402997a200a61f3841680272d24009cb37002700a4009c0450027002c009c4a300270594009403f86ce00fe32087b080272cdc009c013007f00a401fc045007f029c01fc03f00af004c02bc02900af2cdc02bc04500af029c02bcb4300af3e2c02bc04700af002c02bc4a300af056402bc0b700af36c402bce7f00af00d402bca5900af111c02bc36700af391c02bc2d700af0a8402bc1e900af045402bc00500af004402bcb4b00af183402bc26100af1ec402bc4af00af35fc02bc0fd00af0f4c02bc3dd00af063c02bc0d900af333c163403f808e00fe56d803e808b002c59c40439672002a014c02900872cdc021c0130087010c022c367008b011402bcb4b00af19043d84045808e011659b80458026011601480458086011652c8045888e01161b380458a7201160a480459cfe011610480459c8e0116000804585ae0116150804583d2011608a8045800a01165a180459f16011602280578c26015e10180579afe015e6d8805780ae0176041805d802201762d2805d890e01765a5805d965e0176306805d8b2201763d8805d895e0176290805d8a360176381805d831e0176313805d80360176406805d81be14c202bcb3700af011402bc04700af004c02bcadb00af1fec01240458b0a2d2a021c539008700d4021c585169500fe3fd802480532cdc014c013005314e4014c2d3005300a401fc035007f0d9c3dc4035888a018a014c53900532cdc014c2d300530ae4014cb4b005310c4014c7b900531554014c4fd005314cc014c2390053087c0214013966e004e02380138002004e5a08013800a004e1998013864e004e0098029805200d615c8035836e00d60ac8035816e00d620b8035965e00d605d803597a200d613b80358a0200d612a8035967e00d656382728053002c59c4013802600a60058b3880272d2c009c5550027004c014c029006b00d401fc6410afd00d60148035808e00d659b8035969600d63678035863200d628884d28053011c014cb3700532d2c014c6cf0053004c014c029006b0c6401ac2e3006b155401ac327006b391c01ac2d7006b0a8401ac1e9006b045401acb43006b3e2c01ac57d006b073401ac135006b00d401fcb27007f004401fce7f007f151c01fc511007f12dc01fcdb1007f16ac01fc0ed007f35fc01fce05007f02dc01fc7a3007f036401fc01b0a6100d65a1803580c600d6266803583ba00d63fc80358a2203b2014c555005312bc2be40138d9e004e30180139696004e2aa80138002004e5a08013802600a60d88029805200d65a18035871600d60498035889e1862014cb4b00530d9c014c0630053011c014c7fb0069004e36780139696004e59b801385c6004e2aa8013802600a610f82388027011c009cb4b00272cdc009c2e300271554009c01300531fec13f4013966e004e19980139696004e36780138632004e1b380138aaa004e17180138c06004e05880138016004e27f801380c6004e04180138116004e02b80138112004e0ec8013898a004e15480138242004e0958013823a004e0998013826e004e0098029882e00a60ac8029894624a2009c02900270d9c009c04700270004009cb4100270014009c3b700272cbc009c013007f0b3401fc053007f2d3401fc07d007f00fc022c04500bb00cc02ec1f10fc9015e3fd804680870b3c021c2b10087182c021c0a500871314021c04300af0a1402bc1610d59011e59a80479666011e00580479672011e5a4804780f2011e08b8047816a011e1098047808e015e59b8057856a015e169805780ae01761b3805d8a76017602e80698d9e017a02ecb4b00bb155402ecb3700bb0ac402ec2690631015e59c80578656015e1808110808f2cd4023c117008f02d4023c213008f03e4023cb33008f002c023cb39008f2d24023c079008f0da4023caab008f017c023c367008f011c02bc05700bb094c02ec05d00d30564034c2f500d31184034cb2f00d3153c034c18b00d301a4035c72f00d72d0c035cb4b00d70314035c55500d71ec4035c45700d70de4035c6630bb101a68058069966a01a600580699cfe01a670380699b6201a65998069939201a601e80699c2e01a61fd8069967201a608b8069816a01a6109806980f201a61b48069955601a602f806986ce01a60238069856a01a672280698e6a01a638c8069822a01a639f806989ba01a607c806980ae01a6129806980ba01a60ac806988c201a65978069830601a66bf80698df601a600c8069805601a61cd806981c201a66d38069862601a670980698e2201a639980698e7201a60c48069850e01a63958069873e01a60e780698e4e01a64118069831601a62a7806985fe01a65a48069a03e01a60008069968201a615080699fc201a64cc806986e201a65a580698a8e01a61648069968601a67c581be80bb0174034cb3500d32ccc034c07900d3002c034cb3900d32aac034cb4900d31cbc034405d966a017608b805d816a0176109805d8016))) (q (ReplayFast.packedGroup 6 0xbd403e4261973e01f212fc2dd00f90976005830884b7002c186425980162caa12ac00b060d0936005830a8407080c03e423d889a2cba0adc07d02b708f40adcb3502b7101c0adca1f02b508f603e823d847a0936053824d85a609365a5824d8b0a09360e6824d8a22124a11ec07d047b002c11ec01d047b056411ec2d3047b08f4126cb43049b1304126c3ed049b2d2c126c585049b0734126c297049b122c126c8f5049b0774126c1ad049b04ec126c94b167d08f60b2807c846319043d8422583de15ea10ec53d1691082e29d8b4883ff155c5a441f98ab22d220f8c551169107be2a98b4883d70f645a441e187a62d220ecc569169107362aa8b488397129c5a441bf896e2d220dbc535169106c62998b48835f0f745a441ad87d22d220cfc4af1691067627d8b48832f146459a418f86062cd206dc13301b5031609980c482fb26645a441738ff62cd2058c41f016105be09981ae821f0fe4087416d901a2cd2043d00b010d05a6044816988f61c620b1c08902c71cd438c415d8112057640d871882af1afc26e41558e7e1372035c08900d50536044887482930224479413d81121e9209bcb2300c504ce160807c815b08cc056c0ad0c4904ae599812b880e0c12094c1dd0253190440341278f82049e274812782da178a092c6cf15b5048603e8121966e048616a81218b26048609282ac823b002c08ec3650611045e00d81178032145a08ac407049904461fc8882820f11042ed403f811200fe5a4803f8f6a00fe3d8803f87ba00fe07e803f84f214c2009c013007f2cdc01fcb4b007f01f401fcb49007f029c01fc2d3007f161401fc555007f183401fc5110925004e5a58013807e004e52d80138026041e08381118fc6127a083c07d020f041c088cb3f02232d0c088cad1022309cc088cb4b02232d24088c367022325dc088c55502230ba4088c32902230b74088c5d9022316a4088c51108a9004e0ac80138222004e0098b36822301f4088c00b0039004e0ac80138222004e005801380fa004e5a58013820e004e59f801393da004e5a480138e3a004e1b380138026045616e81158f620456184811585da04564cf81158b06045625d8115845204561ee811583fe1d82088c7d50223044408acacb1099044603e811180160446263811182b2044638e811186ce044616f81118612044617681118a3e04461ce81119026044636787b8820f0d9c05940f981121d7a06fc20b081d036e0c583b0818b0604062c211035d02fe0b98b48812b08a404ac113012902d628788888163150c0b740ad91c22cd2052c07d014b381c052c38f1c090276425836081270224049c03d0127385c049c70f01271ccc049c73901270eb4049cda501271164049ce1301271c2c049c72b01270e7c049c3f101270fec049c81b01271c64049c189012710ac049c4dd012735c4049cd8701273684049c8a50127383c049c70701271c9c049c8230127054c049cec7012708b4049c8b70127228c049c43f012708f4282408b87360382044c00b1cfd01f60058b3880f30fb403cc3cf03d101ae23c873880d31bec034c85b00d3385c034c70f00d31c44034ce1f00d3384c034c68f00d31164034cd7106b10176012833a808f2d04023c067008f103432c4029841200a2021c6cf092500a644a82ec804b0ae4012c00b16710086204893c80270cd45a4400587f21282000cb3300030004002c00b167100060098001808e00060028001969200065a5800185ba00062aa8001800200861b38021800e008631880218a6600862d180218e9a008624980218ff60baa003caab006900061528001800e00060ac8001802600061508001808e000627180018002008655580218fc600d2000cb4900032d2c000c5550003004c000c007000315f4000c00100432d04010c2dd0043011c010c021004b0a94012c159004b0a84012c4e3004b02ec012c57b004b03ac012c0fb004b08a4012c005004b0f74012c361004b027400bcb2f002f089400bc017004b0a14012c08d099d001e0038025901a011a00ec2b90ef9001e003801d96860076009801d808e0076000801d96820076002801d80420076597801d8c820076005801d8c46007659c801d8f920076209801d96860076320801d800200765a0801d87161472003c013000f0da4003c047000f0014003c029000f0084003cb2f000f0074003cb3f000f011c003c71d000f004c003c369000f00a4003c021000f2cbc003c005000f001c012caab004b0094021c76900871dc4021c7cd008724fc021c03500870d9c021ca5900872d24021c229008701a4021cb4b00871ec4021c2dd00871554021c26100870f74021c2ed00871fec021c76100870f1c3534025808e009638e8025800e009602e802580260096021802587720092034c05900d31f2c034c63d0c5500965a480258ff6009202ecb2700bb2ce402ecb4b00bb020c02ec2dd00bb013c18440078016001e59c8007800e0176176805d85ba2d2a003c047000f004c003c369000f002c003c057000f1c74003c00700bb27c402ec9ed00bb17c402ecaab00bb27c402ec9ed00bb131c02ec81300bb1eec44640579672015e15c877c800f011c003c013000f0da4003c029000f2d24003c021000f2cbc003c005000f0004003cb41000f1404003c623000f0f4c003c3dd000f0d84003c7cb000f) (q (ReplayFast.packedGroup 6 0x656291812c832306440cacb4b032b080c0964191966606465a18191969606460c881958406050a0c8c191032b118c0cac367032b06fc0cac20b032b09240cac245032b018c0cac083032b04dc0cac203032b2d2c0cac19503732cbc0dcc055037307440dcc1b903772d040ddc407037506e626781b981321bca0cac063032b020c0cac3f9037506460df81918afa06460e68b4a830f076c090418387f212920b6cb4b02db0a3c0b6c2a902db081411c409b9686026e1f3809b803e026e01a809b8d9e026e031809b8106026e3d1809b9696026e1cc809b8752026e1f9809b8262026e59b809b851e026e154809b8922026a098c40702632b6407fc0ff0e8104be0a4812f835204be16b80b48227006408640ff905a08aa07bc701081d015e37d805786e620ba00fc80d003f2cd400fc463003f007c02bcb3700af009402bc12f00af03dc02b40a18ed60432037c7af08d1012e2ba804b839206e2023c1cd008f097c13f401f9696007e00f8047808e08c200fcb33003f011c00fc0ff003f028400fc085003f0fe400fc407003f2cbc00fcb41003f04c400fc16d003f01bc00fc7a3003f203400fc01f00970794025c315009722ac025c31b00970e24025c39100970194025c52f00970dbc025c18700970754275401f9686007e023801f8142007e203801f82da007e3d1801f803e012e406804b8ee2012e3b2804b8ed2012e1f3804b8096044e037811387f2044e5978113967e044e30e81138f9a044e00081138d1a044e20b81138226060e1b181838706060e11481838192060e1a3836082272cfc089c9510227101c089cb4102271094089c0850227011c089c3870227119c089c7ef02271f6c089c31702270e5c089c11303070e441b0416d82661e8a098c13102db04cc0b64131808e04c60508131880e04c65a0813180de04c61fc8131965e04c60b68131901a04c60988183830606461b0819181920646109848c83072d0c0c1c04703070f9c0c1c1f9050501be07f806e826302c4098c1eb0263136459f40a19686028634680a187ce1272037cb4100df019c037c5831695011e3d184628043391415c401f901a007e180801f81fe007e59a801f88c6007e010801f849a007e0ac801f803e011e037804782ce011e3cc80478576011e3cd8047959a011e1fc8047965e011e0c180478302011e0c5804796c6011e2468047842a011e409804786d2011e1d0804785f6011e1be8047942a011e02380a184520282023c3f9008f2cbc023c085008f2d04023c463008f1074023c419008f0e2c023c509008f0db4023c047026307dc098c1fd0263072c1b840a1810602861fc80a1965e028604280a188c6028607f80a19686028649280a18ff202863ef80a1872e028614a80a1808e02861fa80a18322028625c80a18aea028631380a184260d82037c02100df0934037cb3500df118c1e2401f966a007e231801f803e01be59a806f88c601be180806f82ce01be3cd806f87f201be16f8b2e80432cd4010c305004309dc010c26f00430b1c010c301004303fc010c0a100430f9c010cb4300430084037c16700df1e64037c79b00df2b341794021858e008659a802188c60086128802184ae00860ca802180de008640580218d9e00865a580218b7200863208021804204c60988225844a0d82050c30501430b1c050cb350143118c050c0ff01430284183c4c3060f0944183c257060f0654183c06f060f202c183c399060f1b3c183cb41060f2d2c183c1f3060f07bc183c225060f0194183c139060f14442f040a1966a028623180a1860a02860b380a1809e028656680a188fe028640580a181422cba182c25b060b097c5a5430387f20c0e394879a86030824180c2c304b50bfe4678b40856f190415b40ff81fe0bfe4068b3481ff16bc07fc13301ff2ccc07fc0ff05ff07ec17fc2ff0603130c180c4b106030244180c47702f90bfe09982ff8ba20bfe0ac849c81ff03fc17fcb3305ff12fc17fc13305ff16bc17fc1fb05ff1d0417fc3a705ff1dc417fc80d05ff059c17fc49705ff095c17fc38d05ff084423b42f9945e0be6513837481ff03fc59b423b84be08ee0e683f681ff139c07fcb4101ff056c599407d82ca01f632080fe806b00d403e400b801608ea0b5c07d02d7002c2514007800e01f209fc16b00f904b6005813e811302240964101801604020bbc08902ed0bde01a807c80bf017c03e42ab855601f20e2c1c500f9029e053807c80af002c02b401d80fa0076005801c84df002c137429180160a4217ac00b06110b8603e82e180160b82174c00b061907460e8807c85cf0dac03e42e5862201f2132c08904c90b8e03e82e380160b9a086c08902190b7e195807c85170224145411f8016047a0e9c08903a5050e005814283eb02240fa41c38112070a16ec3c300f9042e805810a85af0224411419ba016066a16ac0890bf900ee01d807c85a7156c03e42cf93a201f2041c08300f90b364cf807c836b06d403e42cb801626fa164c5fb00f90b1e16f807c858b1e8403e411980160462161c7c500f90b068058776857f02241ca42b9811210fa15bc51d00f90ad6005864c8567117403e42ad801616da154c2d500f9081e103807c8403080403e416182c201f20a7c14f00f90a9617f807c851f0ad403e416582ca01f213cc2d300f909de17c807c84d3) (ReplayFast.packedGroup 6 0x2d2c052c21b014b1c9c052c2d7014b0284052c9151259028605f80a1807e028612180a18036057a03ec28f00fb2cdc03ec49b00fb007c03ecccf00fb030403ece4500fb36c403ecb3300fb272403ec03d00fb1e2403ec19100fb35fc03ec15500fb1bec03ecda500fb116403ece1900fb058c03ecd7100fb361c03ecda100fb229403ece1500fb1c4403ec14d00fb062403ec1df00fb04f403ec13300fb001c03ecb2300fb020c03ec04900fb11c403ecb2f00fb01bc03eced100fb00a403ecf8b00fb3f8403ec01100fb407c03ec18500fb0b0403ecb4b00fb087403ec20b00fb092c03ec92d00fb381c03ec10d00fb086c03ec01b00fb006403ec72700e70b5c14d406f803e01be05e806f826601be599806f810601be147806f966e01be0d6806f816601be3e9806f86ce01be122806f82b201be17b806f821e03fa024cb4b00930124037c1ad00df22ac14b4049805201267c58049826601260038049964601260088049a03e01260c28049858201265a58049851e012672280499b6201265998049966e01264e48049807a01263c48049832201266bf8049893601260aa80498df601266d2804988b2012670c804982c6012600f8049999e012659f80499da20126024806f82b201be134806f80de01ce1688073870e01ce451807383d201ce06c8073903a01ce0608073873601ce6c380739b4201ce45280739c2a01ce3888073829a01ce76480739dc601ce1e0807380e601f6347807d83be01f6270807d827a01f636e807d895601f6202807d85ae01f6708807d839a01f6393807d8bd201f6382807d88da01f6703807d888e01f605b807d85ee01f600d807d8d9e08e2039c26900e72d2c039cb3300e70a3c039cb3700e72724039c49b00e736c4039c01f00e7333c039c19100e735fc039c09d00e70734039c5e900e703c4039c1a500e70844039c1c300e709fc039ce0700e703ac039c24b0af501be0c8806f803e01be667806f826601be147806f969601be003806f805201be7c5806f809201be0ac806f802201be599806f966e01be4e4806f893601be722806f9b6201be6bf806f800a01be24f806f800201be06c806f922a01be1b1806f885e01be496806f84d601be70380a080932ccc024c25f05d900a65a5802982ca00a6014804984120ad2014cb330053020c014c00700532c8c014c02900932cfc024c01f009326ac024c5d7009301f4024c0590093268c024c03b00930a3c024cb3700930124037c4b900df1f6c037c06f00e70e2c039cb4100e714b4039c357034101be5a5806f922a01be5a5806f89aa01be099806f800e01be00f806f935601be599806f810601be2eb806f82ca01be320806f969601be147806f966e01be1b3806f826201be5a0806f819622f2024c28f00932cdc024c13300932ccc024c08300930834024c47100932cfc024c01f0093175c024c07d00930164024c16500931904024c10500932d2c024c575009325fc024c36700930874024c24500930bdc024c13100932aa4024c0ff00932d04024c7cd00930214024c38b0093032c024c66d00930d84024c073006500a600f802982ca00a65a58029966600a61f08029915600a60728029872600a2003cb33000f020c003cb4b000f007c003cb43000f0594003c641000f001c024cb3f00930f84024cb2f009301bc024c46900930824024c8ab00930e4c024c2cb0a51001e14780079c8a001e6d880079666001e59b80079392001e01e80078f12001e0c880079afe001e24d800782aa001e37d80079b4a001e22c80079c32001e0b180079686001e052800780d2001e0a680078312001e7098007803e001e320800782ca001e09980078106001e80f8007830a001e16080079696001e66780078376001e1b38007843a001e1248007800e012606c804980fa01260828049818201261cd804984360126143804982920126393804985ae01260ca804982160126024814b87c2052e455814b866e052e0728029965e00a6014846880933b1c024c3f100930f04024cb43009310f4024cf8d00933b44024c2a7009312ac024c36300933adc024c0030093052c024c65b00930d84024c04908e506565a18195832a2d2a0ddcb43037713545a5417d967e05f6320817d807605f62ee87d882db0e2c0b6c8bb02d905c6393817188d605c67238171893611d204ec915013b073404e416d856e2d0a09cc371027305f409cc1ff02730d9c09ccad902731b3c09cc2c30471032601a80c99696032636780c983e205b204dc19f01371394191401f8136007e599801f803e03265a580c9839a032606481398d0604e61b382f681932d2c064c1cd0193007c064c25f0193026c064cb3301932d0c064c035019312cc064c36701931f9c064cb2f01931ec4064c57d019303f4064c2f501931444064c2cd01931764064c171019304e4064c0c90377200c0a2409b8d9e026e161809b9696026e0e6809b8bd2026e11c809b8422026e04d81bb9006212204dc2c301371b3c04dcb4b0137073404dc5e9013708e404dc1bb01372d0c04dcb33013712cc04dcb2f0137064c04dc4930137122c04dc2f50137144404dc2cd0137145404dc50b013723d404dc3670137026c0e4c7c10393200c19e41bb858606ee36781bb969606ee0e681bb82ca06ee15a81bb8c8224a20dcc19f064506563208195852e))))) (q (q (q (ReplayFast.packedGroup 6 0xe59b80039392000e6d880038322000e6bf8003999e000e24d80038052000e347800383be000e2238003814a000e0a480039c8a000e393800385ae000e763800382aa000e0348003829a000e1f88003807a000e3c480038df6000e6d2800388b2000e70c800382c6000e0c480039696000e05f8003800600e61088039826600e65998039969600e600f8039800e00e6031803986ce00e605f8039851e00e672280399b6200e659b8039939200e601e80398f1200e60c880399afe00e624d803982aa00e637d80399b4a00e622c80399c3200e60b18039888e00e60348039829a00e60c48039999e00e601480398d1e00e60ef8039814a00e60a4803987e200e6393803985ae00e6763803983ca00e615780398d0600e65a180399f1600e659f80398bd200e6001803984be00e62bd80398a4e00e63f3803980720126142804981ce0126075804984a601262a7804985da01260b38049876a2cba001cb4b0007097c001c001000724b4001d01f00070614001c2c1000708e4001c0f100071b3c001c36100071cbc001c003121500e65a5803984be00e60008039803e00e61578039826600e6003803980c600e61b380398d0600e65a18039925a00e6599803983ca00e659f80399f1600e676880398afa00e61478039966e00e64e480399b6200e60c880399afe00e66678039893600e601480398d1e00e60ef8039888e00e60528039829200e63f38039a03e00e60c28039858200e67228039811a00e604c803984a600e62eb8039817a00e60768039965e00e620080398a4600e60bb818280532d2c014c367005302fc014c7e700530734014c25f00531ec4014c57d00530274014c19f005303c4014c1450053084405440079696001e5998007851e001e59b80079392001e24d80079b62001e0998007803e001e66780078322001e6bf80078106001e0038029964600a600880299fc200a601480399f1600e6024803988e200e6597803980de00e6768803980fa00e648a8039839a00e649680398bd200e601c80738e4201ce38e807391de01ce70381c280732d2c01cc25f0073007c01cc1cd0073212c01cc5e90073245401cc133007311c401cd01f0073061401cc2c1007336c401ccb3300730a3c01ccccf0073064401ccd7f00730e9c01cc4490073021401cc0730073381c01cc2350073092c01cc039011709fc045c0ef0f6101ce72280739c3e01ce59b8073939201ce24d807382aa01ce37d80739b4a01ce22c807381b201ce0608073811601ce6d08073914a01ce70a80738e1601ce09e8073807a01ce3c480739c3201ce0b180738e1e01ce0a68073831201ce0fa8073844601ce0d2807280732d2c01cc25f0073073401cc84b007317a401cc91500732cbc01cc0bd0073091c01cc235007300e4050c55f01430a04050c09901e101f603e80a18ff6381a03ec0a100fb01f4089c28f02273914089cdb102272ccc089cb3702272724089c03d02271e24089c191022735fc089c49b02270554089c6fb02273694089c45902273864089c16302271a3c089cd710227361c089cda102272294089ce1502271c44089c14d02270624089c01f0227333c089c1df022704f4089c3f102270f04089c1330227001c089cb230227020c089c049022711c4089cb2f022701bc089cb3f02270834089c02902273e2c089c0110227407c089c18502270b04089cb4b02270294089c72702270b5c089cec702270a9c089c1e70227100c089c1a102270ecc089c7cd0227125c089c8d102271774089c1af02270784089c0d90227044c13840a1800e02865a580a1922a24b203ec28f00fb391403ecdb100fb2ccc03ecb3700fb272403ec03d00fb1e2403ec19100fb35fc03ec49b00fb055403ec6fb00fb369403ec45900fb386403ec16300fb1a3c03ecd7100fb361c03ecda100fb229403ece1500fb1c4403ec14d00fb062403ec01f00fb333c03ec1df00fb04f403ec3f100fb0f0403ec13300fb001c03ecb2300fb020c03ec04900fb11c403ecb2f00fb01bc03ec02900fb3e2c03ed01f00fb061403ec2c100fb2d2c03ec15900fb01f4050c44701430294050c72701430b5c050c0a1029714b40a5c1a102970bec0a5c1e903cd028614780a19c8a028659980a1966e02864e480a19b6202860c880a19afe028600f80a1999e028624d80a18d1e02860ef80a1827a028601e80a182aa028637d80a19b4a028622c80a19c3202866b880a19b0e02866d080a1914a028670a80a18e2202860a680a180fa028622380a1814a028639380a185ae02861b380a18f1202860b180a18312028609980a1800e028604180a18092028623880a1965e028601480a19f16028600880a1969602865a080a181360286050814b922a24b2052c155014b1a3c052cd71014b361c052cda1014b2294052ce0f014b108c10b407d80fa02963fd8e0680fb04cc03ec00700fb2ccc03ec15900fb020c03ec28f00fb2cdc03ec13100fb2d0403ec04900fb11c403ecb2f00fb1a3c03ec0d900fb01f4052c09b014b36c4052c9c9014b0644052cd7f014b126c052c01f014b333c052c0c1014b3914052c03d014b1e24052c155014b1bec052cda5014b1164052ce19014b058c052cd71014b361c052cda1014b2294052ce15014b1c44052c14d014b0624052c1df014b04f4052c029014b3e2c052c011014b) (ReplayFast.packedGroup 6 0x1f6703807d844601f60e9807d85ae01f61a0807d870201f638b807d822a0a6a039c01f00e71904039c16500e704cc039cb3300e700a4039c2f700e71b3c039c00300e70e0c039cb4b00e70734039c25f00e7031c136406f93e201be3908884809304cc024c0290093018c024c0390093000c024c38300932d2c024c28f00932ccc024cb370093007c024cf8b00933e34024c16500931904024c9ab0093175c024c13100932d04024c38b0093032c45e4029800e00a6001802986ce00a616c802985b600a601480499f1601267c6804982ca01263208049922205f2014c36700532d2c014c4d50053000c014c2db005304cc014ca5700530bf4014c2d9005300e4014c00700532cfc014c28f00532cdc014cb330053407c014cb4300530124014c02900df042c037c01100df1ebc037c9f500df02e4037c72f00df1f3c037c90700df2004037c20d00df025c037c3eb00df03dc037c2f900df0a642294049967e01265998049880e0126260804991fe01263a0804987d6012620581c6805304cc014cb330053001c014cb3f00532d0c014c28f00533914014cb370053126c014c155005336c4014c191005335fc014c447005301a4014c14d00532724014c01f0053333c014c02900931a3c024c1df00930294024c14900930fc4024c72700930b5c024c153009300f4024c78900931bec024cda500931164024ce190093058c024c1890093000c024c2fd00930b6c024c04900df02f4037cb4b00df0d9c037c0bf00df0b64037c7e700df00e4037c38300df0a74037cb4100df3c14037c0b500df09c4037c09b00df0364037c06f00e70564039c35500e7057c039c07300fb3f8403ec7c900fb27d441c407382b201ce01480738d1e01ce1478073966e01ce24d8073803e01ce6678073800601ce72280739b6201ce5998073939201ce01e80738f1201ce0c880739afe01ce0aa80738df601ce6d2807388b201ce70c807382c601ce223807380d201ce0a68073831201ce0ef8073814a01ce0a480738e4e01ce16b8073969601ce1b38073817e01ce1c1807384e201ce16d807385b201ce0038073967e01ce0998073a03e01ce0c28073858201ce0bd80739ef601ce4cb80738f9601ce29387d880df2724037c03d00df1e24037c49b00df0554037c6fb00df3694037c45900df3864037c16300df01a4037c14d00df0624037d01f00df197c037c00500df0064037c0c300df0ae4037c07100df153c037c19b00df0d4409c4039800e00e659f8039800600e61c18039969600e614780399c8a00e66d88039966600e659b8039939200e601e80398f1200e60c880399afe00e624d803982aa00e637d80399b4a00e622c80399c3200e60b18039826600e680f8039803e00e66678039897e00e650a8039810600e65058039943600e650f8039821600e6031803991be00e65a0803986ce00e622380398fce00e6014803985b200e617e803985b600e60ef8039817e00e60348039814a00e609e8039829a00e63938039831200e616b8039809200e60dc8039807201be0ac806f854a01be0b2806f8fbe01be7c5806f872e01be05a806f8a5601be1aa8546807300e4037cb3300df04cc037ca1f00df0a3c037ce4500df2cdc037c49b00df0554037cdb100df0644037cd7f00df020c037c06300df111c037c06900df0534037c9c900df007c037cccf00df282c037ca1b00df237c037c1df00df04f4037c02900df0294037c72700df0b5c037c03d00df1e24037c6fb00df3694037c45900df3864037c16300df0624037c36700df149c037cb4b00df02fc037c00300df0b6c037c2fd00df0b64037d01f00df2854037c10b00df001c037cb3f00df0e0c037c2a100df0a74037c18500df0b04037c17d00df3e2c037c27100df01bc039c78f00e71e44039c7cb11a101be6d8806f966601be4e4806f893601be223806f941601be50d806f91be01be0ef806f827a01be06c806f967e01be219806f881e01be1f5806f881601be1d7806f80de01ce7bd8073932e01ce3e587d880df126c037c15500df36c4037c06900df0534037c3f100df054c037cefd00df3b1c037cb3300df2724037c03d00df1e24037c6fb00df3694037c45900df3864037c16300df0624037c3c100df2854037c10d00df079c037c78300df0064037c7a90bf1012659780498e3e044201cc28f0073391401ccdb100732ccc01ccb370073272401cc03d00731e2401cc191007335fc01cc49b0073055401cc6fb0073369401cc4590073386401cc163007304cc01cc0830073018c01cc447007301a401cc14d0073062401cc01f0073333c01cc0290073029401ccb4b00730d9c01cc0bf0073282c01cca1b0073237c01cc1df0073287c01ccf0500732d0401cd01f0073285401cc10b0073000c01cc38300732d0c01ccf8d007305b401cc1650073190401cc43d00731a0c01cc0af00730b8401cc293007303e401cc11d0073041401cc43b0073081c06640079666001e0998007800e00e6041803980c600e61b380b2800f000c003c28f000f2cdc003cb33000f04cc003c0b3000f0d9c003c249000f0914003c063000f0bdc003c10f000f03dc003c06f000f0f2c59740039696000e0e680038266000e5998003803e000e003800380c6000e1b380038d06000e5a1800383ca000e2f480039f16000e1578003851e)) (q (ReplayFast.packedGroup 6 0xb6139802d893200b624a802d8fbe00b61c3802d969600b61cb802d828a00b6468802d897200b6016857c80cf049408c405382ca014e12682c880931f9c024c04900a72ccc029c05300cf1b3c01a4053859a014e5a580538006050a024cb4b00930124029cb4100a713e4029c20900a7000c0a14049817e012602480538006014e273805380ce014e3fd803280932d2c024c0bf0093160c024c7fb006500e62c0815e8067097c04e402981662cfa013c151020500165a58005804e00160028b3e804f07340724005966600160018005803e001609f800584be00160a18005839a00160028027966e009e1078027804e00a62f48029806600a6014803986ce00e608f803980be00e604180398d9e00e62498039809e00e6158803989ea076a019cb430067000c019c2b30067175c019c2d3006705bc019c08f002d001659980058006001612f8005827e00165a18005856600160a18005841200160e680059c3e00160c880058bae0016002803388c600ce1dd80338afa00ce25c803391a200ce30b8033965e00ce062801788c6005e2f4801782be1d32002c01f000b2ccc002c003000b04fc002cb43000b097c002c2b3000b175c002c24d000b050c002c209000b0734002c915000b17a4002c029000b0d9c002c11f000b001400bc05f002f020c00bc387002f1b3c00bc54b002f04c400bc19d002f122c00bc493002f08e400bcb2f002f2d0400bc0fb002f03ac00bc515002f142c00bc017037900a65998029800600a60a18029841200a612f8029839a00a670f8029832200a61dd80298afa00a62248029897200a628880298a4200a628d802991a200a630b8029965e00a60038029812a00a63f3802980be00a636782cc800f049c003c7c1000f05d42f140058006001609f80059686001612f8005856600160028007965e001e2eb80078286001e70f800780be001e36780078ff60ef2001c01f0007333c001c191000735fc001c13300070a3c001d01f00072ccc001cdb100072cdc001ce450007126c001c9c900070554001c03d00071bec001c78900073694001c45900073864001c16300072d2c001c18500070b04001c003000f0e0c003c00700532cfc014ced1005300e4014c0290067018c019c2f700671b3c019caa900670124019c06f0067237c019c1df006735c4019cd8700673684019c8a5006704f4019c07300673854019cb4300671c44019c137006701b4019c14d00672cbc019c18900670fc4019c0bd00670f04019c03300a7387c029c7b500a70734029c25f00a717a4029c48b00a708e4029c49300a70e04029c01b00a70844029c4ff00a70dd4029c41500a7229c029ce1100a73b14029c46d00a73b7c029c72700a70b5c029c1e700a73b04029cf7b00a7143c029c8eb00a73b6c029c99b00a7112c029c7c900a704c4029c28500a72d04029cf0500a7068c029c01700a7066c029c053084100ce0148033826600ce0018033800e00ce59f803380e600ce5a1803380da00ce5978033817a00ce1478033966600ce59b803385ee00ce01c8033928a00ce3678033969600ce03880339c0e00ce0468033848e00ce11a803387da00ce43e80338f8e00ce07b8033839a00ce12f8033968200ce18b8033810a00ce2f48033850200ce11c8033813200ca038c13300e300a4038c06300e301cc038cb4300e30044038c00300e3001c038cb3f00e301b4038c13700e30a3c038ce4500e32ccc038cb3700e32724038cdb100e30644038cd7f00e3007c038cccf00e3126c038c2f700e32aa4038c03900e301bc038c8df00e3077c038c13d00e30554038cd7100e3361c038c04900e33b44038c38300e3407c038c18500e30b04038cb4b00e3088c038c2d700e301c403ec08b00fb078403e407183be01c609e8071807a01c60aa80718df601c66d2807188b201c670c80719ae201c66c380719b4201c645280719c2a01c63888071829a01c61f8807182a601c677e80718f1201c60b18071831201c61e0807181a201c600c8071821a01c61328071811201c6038828880fb04cc03ec02900fb018c03ec07300fb2d0c03ec01100fb04dc03ec28f00fb391403ecb3300fb2cdc03ec9c900fb36c403ec19100fb35fc03ec01f00fb333c03ec49b00fb0bdc03ecaa900fb000c03ec00700fb2cfc03ec03900fb01bc03ec8df00fb077c03ec13d00fb012403ec38300fb407c03ec18500fb0b0403ecb4b00fb01f404bc1ef011502363fd8e06811723ac045ce45011736c4045cb3301172cdc045c9c9011700f4045c7890117126c045c15501171bec045cda501171164045ce190117058c045c8df011735c4045cd8701173684045c8a501173854045c71101170534045c1890117088c045c1d301170b5c045c34101171c5c045c11504e101f65a5807d800601f61c1807d91d601f6147807d9c8a01f66d8807d966601f659b807d939201f601e807d8f1201f60c8807d9afe01f624d807d82aa01f637d807d9b4a01f622c807d9c3201f60b1807d826601f6014807d85ee01f6554807d800e01f659f807d807201f6037807d91be01f66b8807d9b0e01f66d0807d914a01f670a807d8e2201f60a6807d831201f6039807d968601f609b807d9fc201f600f807d999e01f60ef807d827a01f6024807d9da201f680f807d830a01f6160807d8af601f62e5807d8496) (q (ReplayFast.packedGroup 6 0xa6013802982ca00a67c5802982c200a60a78029801200a61b3802988c600a65998029a03e00a60118029821600a60c28029858200a602f80298d9e00a62878029821200a606e8029841600a610e8029999e00a60a68029831200a60148037966e00de1548037852200de1048037840200de0198037805600de2708037806e00e636b8039918e00e616b80398e4e00e638380399c2200e6202803981b20f5201bc3f1006f0f0401bcb33006f09c401bc1e7006f112401bc0a3006f0d7c24b4033803600ce00780338a8e041a014cd7f005312f4014c15500531bec014cdb10053216c014c68f005335c4014cd870053369c014c45900533864014c78900531c3c014c16900530534014c18900530594014cf8b00530564014cb330053407c014c10b0053018c014c0830053143c014c9c9005304c4014c1df00532d04014cf0500530d34014c0f900530234052402780060b8a011c0090047118c011c3670047000c011c137004704fc5a1400d8012003610e800d801a008e12080239696008e3fd80178f92011a006c009001b118c006c367001b018c006c20b001b0874006c003001b2ccc006c05f001b020c006cb4b001b1b3c006c00d002f2cdc00bc2a9002f0a4400bc2cf002f050400bc209002f175c00bc471002f2cbc00bc205002f032400bc147002f076c00bc361002f013c00bc16704310036001800d85c60036599800d80120036231800d86ce0036031800d8106003602f800d800600360ac800d81fe00362eb800d87f20036597800d801a005e5a580178006050a006c6cf001b0b0c1de4009801a002611480098012005e0198b4a8013002400bc003002f2d2c00bc25f002f050c00bc5830f710036001800d801a005e341801784ea0b92006cb43001b00a4006c00d002f000c00bc039002f0acc00bc25b002f148c00bc31f0cbd0036026800d965e00360c8800d803e0036001800d8092003601c800d84b60036020800d84a200360b3800d891a0036048800d84120036004800d801a005e46d80178096005e02c8017804e005e081801780ea005e00b802386c2008e058802388922d0200bc077002f11245a0400d80720036020800d809a00365a5800d80060036126800d81f600360f0800d835e0036597800d8012003612d800d84120036024800d84a200360b3800d806e0036100800d81b60036246800d812200360a7800d802e0036011800d8a8e00360ec800d8a5e0036292800d8b72003600681f2809b0644026c003009b00a4026c049009b00e4026c25b009b0104026c251009b059c026cb33009b0824026c617009b0fe4026c8db009b2344026c1af009b0784026c9f1009b27b4026cb4b009b2ccc026c003009b096c026c209009b0124026c101009b1e6c026c51f009b1be4026cb37009b04840c740418006010601c804184b601061048041849a010601480418322010605e804181ea010659780419222010630b804191a201061dd8b3280732ccc01cc263007300e4020c0490083000c020c48d008302f4020cb2f00830fe4020c0bb008300a4020c2570083059c020c23d00832d04020c61700830024020c19100830564020c5d100832344020c4b9008327b4020c06500831b94020c05d00832cdc020c5f908e100e60248039800600e613180398bae123201bc4bf006f07ec1d3402783c2009e013857a805b3e2c016c47d005b3e44016c489005b0e94016c0870309008e05f80238072008e2c1802381220102004c2c3001300b4004cb2f00130124004c0030013007c004c0bd00130944004c18b00130604004c167001336c4004cb330013381c004c3fb001300a4004c0050013333c004c191001335fc004c25b00130934004c2090013053c004c16100130594004c44900132d0c004cf8b00132d04004cf0500130804004c05300131694004c04f0013019c004c01100132d2c004c0bf0013151c004c15f00130514004c0090047093c011c4df00470d44011c1e300471a3c011c03d00470eb4011ce1700473694011c70f00471164011c1690047384c011c70b004701ac011c189004701b4011c5910047176c011c4db00470d24011c0ab00470d3c011c19700472d34011c1af00470c84011c04d0047040c011c023006d01b6599806d874e01b6212806d883601b66d8806d9afe01b659b806d9c8a01b624d806d8eca01b603f806d814a01b6307806d917203e2029cb4b00a70124029ce0700a70644029cd7f00a7000c029c01f00a700b4029cb2f00a72ccc029ca0b00a7286c029c8df00a70eb4029c0bd00a70944029c18100a7062c029c1b300a705e4029ce1700a70fec029c00500a71c3c029c16900a736c4029cda500a71164029ce1300a71c2c029c06b00a70624029c08300a70464029ca1500a70934029c16500a7059c029c25b00a70824029c44900a73c14029cb4100a73e2c029d01f00a7333c029c0bf00a7057c029c59100a7163c029c35100a72cdc029ce4500a700cc029c82100a7126c029c13d00a70294029c0d900a70fc4029c72700a70304029cefb00a70b5c029c4e100a71d3c029c15300a70a2c085402d809200b6014802d800600b600f802d832200b630b802d966600b61dd802d87f200b6028802d80a600b65a1802d858600b612d802d856600b6104802d890200b62eb802d897e00b6041802d8232) (ReplayFast.packedGroup 6 0x2ccc027c7b1009f0734027c297009f16cc027c5110085012612f804996860126320804980120126597804996660126018804980be01260b280498c460126176804981ae01260678049889201260b68b408087010c17b40098092002612f8009813a00260ac800984ba0026104800996660026004804f87f2013e027807b968601ee320807b8f6201ee1b3807b810a01ee413840e809f008c027c25f009f0274027c159009f2ccc027c3f9009f0974027c209009f0024027c06f009f0734027c04f00f7012403dc3eb00f7102c03dc40f00f7209c03dc08500f70d9c03dc34300f70bbc03dc1e500f71ec403dc8c100f72cfc03dc1dd00f7185c03dc07b014323ec11b409d80da2cca04dc1370137133404dc36701371904141400d801a05c2004c3030011026611d8008812f1fec004409582560022009c013001101e603c800880d30034034403f801a00fa001c003012b02b4004401f803e05a2049c7fb001102460068092811f007c0b1408d803e0572005c00b0011022e00681ce811313e40044085800608ca03fc00d050d01f6006827c80ef000c3f04075801a0b52039c00d044501c600681a880df121c004406d816e0022033c00d0851019600682be80bf000c3d140598c4a002202ac45b0011014e2178008809f1c94004404d94b60022025ca59001101261db8008808f1f8c0044045801a383a020c00d1c2500e60068e1680631c74004402f901a0022014c7fb0011008e0118029837e00a60798b4a80470024011c1bf00472d2c011c2030047008c014cb330053097c014c25d00530564014c1610053053c014c035005302dc014c6cf00532cbc014c055005300e4014c1ed00530734014c899005300a4017c493005f03ac017c4fd005f13b4017c17f005f0bac017c27b005f0664017c031005f07040174037837e00de01b8041968601065a580418c82226201cc7fb001100de0118037806e00e65a58039826e00e607981be806f008c01bd01f0215008e0118037837e00de01b80398b6615f201bc1cd169500ce0048033800600ce1e782f0805706dc015c1af008900a607a8296804f000c0b940238406008e174802384be2d2a00fc3fb001b000c7024009966a000a002cb33000b0214002c5a5000b286c28f40039696000e004800388c6000e1b3800380c6000e00180059666001602f800581060016002800d88d200361fc800d8412003612a800d852200360ac800d81fe2cda002c009000b0d9c002c463000b2ccc002d01f000b008c002c10b000b0644002cd7f000b0034002c4bd000b0554002c6fb000b36c4002c85b000b1e24002c05f000b1b3c002c109000b0374002c20b000b0874002c005003f000c00fc027003f056400fc14f003f058400fc165003f3e2c00fc037003f1a3c00fcd71003f361c00fcda7003f116400fce19003f1c3c00fc169003f00e400fc029003f06b400fc4ad003f010400fc209003f080400fc277003f00cc00fc02b003f138400fc6d7003f229400fce15003f1c2c00fc06b003f062400fc01f008f2cdc023ce47008f04d4023c6dd008f1014023ce11008f1c1c023c727008f0b5c023c271008f028c023c1870a59007e0c8801f9afe007e006801f897a007e0aa801f8df6007e6d8801f90b6007e347801f9ae2007e6c3801f9b4e007e22c801f9c32007e3c4801f800a007e387801f82d2007e36b801f914a007e70a801f8e16007e035801f8312007e004801f88c6007e1b3801f80c6007e599801f8106007e00f8047999e011e4e480478262011e3fd80479c0e011e052812e8083008c020c027008300dc020c039008300a4020c8ab00830394020c15900830024020c46300830d9c020c06300832ccc020c0830083000c020c25b00830a44020c2e700832cdc020c131168100e60138039806e00e634780399b6200e65998039801a00e625e8039803e00e66678039832200e66bf8039807201061488041966e01067228041939201060ef813c807336c401cc191007335fc01cc00d007312f401cc15500731bec01cc027007300dc01cc68f007335c401ccd870073369c01cc4590073058401cc14f0073002401cc3670073118c01ccb330073017c01cc6cf0073082c01cc0050073080401cc277007300cc01cc02b0073138401cc6d70073229401cce1500731c2c01cc14900731c1c01cc7fb0073381c7074037801200de1b3803788c600de599803780be00de3678037841600de001803784be00de0a18037839a00de0ce8037847200de249803781d600de0c982ea8053007c014c02700530594014cf8b00530584014c14f00530564014c00900530d9c014c46300532ccc014d01f0053008c014c10b00530644014cd7f00530034014c4bd00530554014c6fb005336c4014c85b00531e24014c05f00531b3c014c0630053020c014c20b00530014014cccf00531a3c014cd710053361c014cda700531164014ce1900531c3c014c169005300a401bce47006f391401bc9c9006f04c401bc2a9006f0a4401bc1df006f080401bc06b006f1fec01bc033006f062401bc0b5006f381c01bc02b006f0b5c01bc0a5006f13840d44029832200a66bf8029801a00a625e802982aa00a637d80299b6200a642d80298d1e00a66b880299b0e00a66d3802988b200a670c80298f1200a600280298e1e00a60b48029803e)))) (q (q (ReplayFast.packedGroup 6 0x1fc007c149001f1c9c007c2d709550016599800580be001601380059c3e00166d880059392001624d800582aa001606c8005999e001606080058736001607080059b4200164528005808a001638380058062001612f8005800200160048005965e00160e6800580ee00160298005870e001604e8005800a003e16b800f80e6003e235800f8046003e6bf800f80e2003e03e800f89c2003e3bd800f8ed6003e00c800f9ad2003e6b3800f857a003e0d5800f802a003e0d3800f8342003e007801180c6004601a8011810600464188798801f0ab4007c45f001f053c007c161001f019c5a64005839a001607280058002001603b80058066001602780058092001659f80058c020016002800f9666003e018800f8cbe003e1ef8050800b0124002cb33000b017c002c027000b387c002cdb1000b2724002c03d000b00e4002c70f000b126c002c155000b0364002cccf000b0304002c39b000b015c002c0e1000b369c002c313000b0104002c70b000b01ac002c04f000b3e2c002c01f000b0624002cda1000b2294002c045000b1c1c002c149000b054c002c077000b01e4002c001000b014c002cb3f000b228c002ced1000b08b4002c011000b00dc002cd7f000b3b04002cedb000b3b1c002c09d000b0fc4002c2a7000b0094002c005001f02245a04005800200160298005914600161c3800580f200160048005965e001601580058ada00167f080059c3e00166d88005966600164e48005807a001601c80058e1e001624d800582aa001606c8005818200161cd800580ae001607080059b4e0016189800580820016385800580d600166d08005914a001602280058e0e00160a4800587e2001677e80059df200162428005806e00166bf8005809e00167c58005800a003e084800f8042003e384800f8102003e1d2800f810e0612002c009000b2cbc002c02b000b2ccc002c031000b117c002c207000b0804002c56d000b3f84002ce1f000b36c4002c9c9000b00f4002c039000b1c3c002c49b000b0554002c0d9000b0304002c39b000b015c002c0e1000b369c002c313000b0104002c70b000b01ac002cda1000b2294002c045000b1c1c002c149000b0fc4002cefd000b3be4002c485000b00dc002cd7f000b0734002c25f000b013c002cf8b000b0d84002c34d000b3bcc002c483000b135c002cf95000b00b4002c709000b0014007c089001f160c007cb2f001f019c007c00f00bb110c2454005881a00162c180059c3e00165998005806200164e480059b62001624d800580fa001603280058572001615e8005834a001672280058342001602e8005800a0182016c3db005b20d4016c02d00f7022478240118022018a010c3610043005c010c01900430884010c07d0041019e27e80679682019e0158067870a019e0038360804b15b4012cfe1004b2ccc012c05f004b009c012ce1f004b36c4012c9c9004b00f4012c039004b1c3c012c49b004b0554012c0d9004b333c012c0c1004b0e6c012c057004b0384012cda7004b0c4c012c041004b1c2c012c06b004b3684012c8a5004b0114012c707004b0524012c3f1004b3bf4012cef9004b1214012c09d004b01dc012c079004b0734012c031004b097c012c04f004b3e2c012c049004b0024012c25d004b0ba4012c14f004b0584012c099004b01ec012c3a5004b0094033c45f00cf0204033ce4500cf1c24033c2b900cf01f4033c067013f101404fc6dd013f138404fcd69013f359c04fc2bd013f069c04fc1a1013f003c04fcb41013f13f404fc3850a550276000809d80ee0276029809d80f202760e6809d9666027602f809d804e027670f809d9b6202764e4809d807a027601c809d8e1e027624d809d82aa027606c809d999e0276060809d8736027602b809d81c202766d3809d86260276020809d8e160276035809d9b420276452809d808a0276383809d829202761f8809d803e02760c4809d84be0276027809d9f160276024809d80120276104809d85da02763d7809d85d202760a7809d82c202767f0809d804602762b6809d81ca02766bf809d967e0276768809d91460276762809d9dbe027677e809d80f60276012809d9c8a0276039809d85ae0276153809d9d82027676d809d9df20276242809d813202761d2809d81020276384809d85720276033809d880a027636e809d89c202763a48d688133021c0c2407b807a01ee01c807b9c3e01ee387807b803e01ee0c4807b80c601ee008807b808601ee116807b89fe01ee27e807b85ae01ee007807b80fa11aa03bc1cd00ef2ccc03bc03100ef097c03bc04900ef021403bc00300ef01ec03bc63100ef00d403bc077013320ac04cc209013303b420b407b84be01ee0e6807b966601ee018807b800601ee069807b81aa01ee042807b813201ee004807b80f6027612e809d85da027604f809d80ee027604e80a19682028627380a19682028620680a1849a028612e80a1965e028610380a1868a028627480a18b660286290857c813b2ccc04ec40701bd01de599807780c601de01a8077810601da03dc08500f7026403dc25f00f7073403dcb3300f700c403dc00300f7002403dc15900f703ac03dc0e300f703a403dc4c100f7172c03dcb4100f7089c03dc25f01e1013e320804f809e01ee1b387b0809f1904027c25f009f04fc027c12d009f) (q (ReplayFast.packedGroup 5 0xbc009c11900272ccc009c4c100272d04009c26100270d9c009c0290027137c009c4e5002704e4009c21f00272d2c009c7b900270734009c7b100270a7c0b540119696004600580118022004e00480139da2004e59f80138046004e6bf801386ce004e05f80139666004e6d8801380da004e02580138026006680f80198032006e5a0801b802a006e1cb801b8076006e7c5801b8216006e00f801b82d6006e010801b834a006e46c801b8036009e013802b925a00ae0d787b0804f0034013c367004f00fc013ce1f01210096005802582d60096154802586ce009604980258a5600963d88025839a009607582ea80432394010c1cb0043067c4b04015802a007e005801f86ce007e05f801f8552007e014801f8f62007e3dc801f835e007e2c9801791da005a00ac029002b002c00ac16b002b0aa400ac2e9002b0d9c00ac7b1002b073400ac1af002b04a400ac0eb002b09fc00a401980160066599801986ce006616e8019855200660048019967e006647f8019889200661048019812e0066155801985d200663d88019839a00660d7801982520066075801984fe005609d8015851a122a008cb3300231cbc008c04b002500360028e4680172cdc002c005169500261b380b2800f035c003c1e10c45001600280079666001e018800786ce001e0e680078afa001e0cf80078972001e3d88007835e001e12f80078166001e59f80078046001e05f80078012001e59780078096001e006800785da001e12e80078016001e28d80078a42001e2888007800e00463e4801186c200463e580118ec20046468859e801b0044006c023001b35fc006c49b001b0554006c049001b013c006c005001b36c4006c069001b1bec006c85b001b00e4006c01f001b2ccc006c9c9001b3694006c459001b0104006c367001b0734006c57d001b067c006c04b001b23bc006cd71001b361c006cda1001b2294006c045001b1c34006c06b001b0624006c013001b407c006c7b1001b06bc006c04d001b24b4006c0d9001b097c006c001001b02cc006ced1001b2cfc006c0bf001b3e2c006c009001b0564006c0fd001b0154006cccf001b228c006c0c1001b3b24006c185001b022c006cee3001b0b04006c149001b0f04006c4ab001b0b5c006c11700190046002801180220056599801580260056025800480230124008c011002b001400ac367002b2ccc00ac031002b1ebc00ac72f002b285400ac799002b20b400ac417002b097c00ac1cd00b500460238004801f008c007cd7f001f01a4007c14d001f1bec007c85b001f00e4007c08f001f0624007cec9001f3b8c007c3c1001f0e6c007c08b001f) (ReplayFast.packedGroup 4 0x584001c1650007053c001c2c500073e2c001c023000735fc001cb4b00070614001c06d00071bec001c06900070734001c2c100070534001c0e50007010c001c18900073b44001c4fd000713fc001c11b00070e6c001c0e10007369c001c22f00070104001c70b000704f4001c3f100070f04001c003001f0214007c079001f014c007c8a3001f003c00acec5002b075c00acedf002b06ac00acefd002b138403a40039666000e00480038016000e00980039696000e014800384f2000e0e680038086000e2768003800600560ac801580da005603180158106005600a80198c8a0066075801981d2006611380198b9604e200ac00b002b0aa400ac1cd00b1004e01480138016004e5a580138b0a004e0538013803a004e13c8013833a004e0e68013859a004e07580138e9a004e249801383620baa008cb3f002322ac008c1ad00230a5c5a540039666000e00480038062000e05d800381c6000a004c04d00130024008cb4300230d9c008c64100231ec45a5400980160026004801182b200460b58011803e2d2a004cb4b00130044004c00900272cfc009c013002b005400cc01f00330e5c00cc353003314ac00cc19f003313b40124011802200665658019839a026a009c0470027002c009c01100271b3c009cacb00272b0c009cac90027))) (q (ReplayFast.packedGroup 3 0x584001c1650007053c001c1b500070bfc001c3990007099c001c05300071804001c8070007123c001c97500070634001c5db0007141c001c377000713f4001c4ff02450006004800196660006005800180be000600080038052000e009800380c6000e04180038556000e0378003965e000e0038003838a000e0b5800384f2000e17b80038d9e000e5a58003833a000e0e68003835e000e02180038916000e28a80038a16000e3e0801680030024000c011000336c4000c00b00032ccc000c00d0003017c000cccf000300a4000c0d90003055c000ce1f00030234000c27900030004001c0130007407c001c1590007) (q (ReplayFast.packedGroup 2 0x2ccc000c01100030014000c00b00030004001cb410007101c001c15b0007287c001c68900071d04001c23f00070224001c7ad00071ea4001c20900070254001c32f00070bdc001c35d00070a8c001c59b00072cb4001cac100072d2c001c2a900071b3c001c06300070964001c2ab000723fc001c0ed0007) (ReplayFast.packedGroup 0 0x90003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6100000010000000120002000000000100020000000000000180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6100000010000000120002000000000100020000000000000180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x6100000010000000120002000000000100020000000000000180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 113, 128, 169, 185, 188, 220, 248, 253, 254] 0x6100000010000000120002000000000100020000000000000180100002000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
